/-
Copyright (c) 2026 Igor Kortchemski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kortchemski
-/
module

public import StableBGWTailBounds.Proofs.Theorem20AuxLogs
import StableBGWTailBounds.Proofs.Theorem4
import BGW.StableTrees.Scalar.ForestDegreeTails
import StableBGWTailBounds.Proofs.ForestTransfer
import StableBGWTailBounds.Proofs.Theorem20AuxDegree

/-!
# Proof of Theorem 20

Concentration of the maximum degree of a uniform noncrossing tree (Theorem 20, `thm:nc`), for the
maximum outdegree of the tree rooted at its first vertex and for the maximum degree of the graph.
The root is treated apart from the forest of its subtrees, whose degrees follow the ordinary law.
-/

public section

open MeasureTheory ProbabilityTheory Filter Function Asymptotics BGW BGW.StableTrees
open BGW.LocallyFinite BGW.Combinatorics.NonCrossingTree BGW.Probability
open scoped ENNReal BigOperators Topology

namespace StableBGWTailBounds

attribute [local instance] Theorem20.noncrossingMeasurableSpace
  Theorem20.noncrossingDiscreteMeasurableSpace

namespace Theorem20

private theorem uniform_upper_eq {n : ℕ} (hn : 2 ≤ n) (b : ℝ) :
    uniformNoncrossingProb {θ : NoncrossingTree n | b ≤ rootedMaxDegree (by omega) θ} =
      (rootModifiedCondSize uniformTreeRootOffspring.toMeasure
        uniformTreeOrdinaryOffspring.toMeasure n).real
        (shapeMaxDegreeEvent (Set.Ici ⌈b⌉₊)) := by
  have he : {θ : NoncrossingTree n | b ≤ rootedMaxDegree (by omega) θ} =
      {θ : NoncrossingTree n | (shape (by omega) θ).toLocallyFinite ∈
        shapeMaxDegreeEvent (Set.Ici ⌈b⌉₊)} := by
    ext θ
    simp only [mem_shapeMaxDegreeEvent]
    constructor
    · intro hθ
      exact Nat.ceil_le.mpr hθ
    · intro hθ
      exact (Nat.le_ceil b).trans (by exact_mod_cast hθ)
  rw [he, uniform_shape_measure hn _ (measurableSet_shapeMaxDegreeEvent _)]

private theorem uniform_lower_eq {n : ℕ} (hn : 2 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    uniformNoncrossingProb {θ : NoncrossingTree n |
        (rootedMaxDegree (by omega) θ : ℝ) ≤ a} =
      (rootModifiedCondSize uniformTreeRootOffspring.toMeasure
        uniformTreeOrdinaryOffspring.toMeasure n).real
        (shapeMaxDegreeEvent (Set.Iic ⌊a⌋₊)) := by
  have he : {θ : NoncrossingTree n | (rootedMaxDegree (by omega) θ : ℝ) ≤ a} =
      {θ : NoncrossingTree n | (shape (by omega) θ).toLocallyFinite ∈
        shapeMaxDegreeEvent (Set.Iic ⌊a⌋₊)} := by
    ext θ
    simp only [mem_shapeMaxDegreeEvent]
    constructor
    · intro hθ
      exact (Nat.le_floor_iff ha).mpr (by exact_mod_cast hθ)
    · intro hθ
      exact (Nat.le_floor_iff ha).mp hθ
  rw [he, uniform_shape_measure hn _ (measurableSet_shapeMaxDegreeEvent _)]

private theorem eventually_rooted_bounds {c : ℝ} (hc : 0 < c) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 2 ≤ n,
      uniformNoncrossingProb {θ : NoncrossingTree n | upperThreshold c n - 1 ≤
          rootedMaxDegree (by omega) θ} ≤ C₁ / Real.logb 3 n ^ c ∧
        uniformNoncrossingProb {θ : NoncrossingTree n |
          (rootedMaxDegree (by omega) θ : ℝ) ≤ lowerThreshold c n} ≤
            C₁ * Real.exp (-C₂ * Real.logb 3 n ^ c) := by
  let B : ℕ → ℝ := fun n =>
    (Real.sqrt (∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw uniformTreeOrdinaryOffspring) /
      Real.sqrt 2) * Real.sqrt n
  let σ := Real.sqrt (∫ z : ℤ, (z : ℝ) ^ 2 ∂stepLaw uniformTreeOrdinaryOffspring) /
    Real.sqrt 2
  let M := 2 / σ
  have hσ : 0 < σ := by
    simpa only [σ, Nat.cast_one, Real.sqrt_one, mul_one] using ordinary_stableDomain.pos 1 (by norm_num)
  have hM : 0 < M := by positivity
  obtain ⟨C₁, C₂, hC₁, hC₂, h4⟩ := theorem4_proof ordinary_stableDomain
    ordinary_project_aperiodic hM
  obtain ⟨T₁, T₂, hT₁, hT₂, htree⟩ := Scalar.exists_treeMaxDegree_tail_bounds
    ordinary_stableDomain (latticeSpan_eq_one_of_aperiodic ordinary_stableDomain.critical
      ordinary_stableDomain.nondegenerate ordinary_project_aperiodic)
  obtain ⟨D, hD, hcomp⟩ := eventually_rootCond_le
  obtain ⟨U, hU, hUpper⟩ := eventually_shifted_upper_tail hc
  obtain ⟨L, hL, hLower⟩ := eventually_lower_tail hc
  obtain ⟨Q, hQ, hCutoff⟩ := eventually_cutoff_tail hc
  let E := max C₁ T₁
  have hE : 0 < E := lt_of_lt_of_le hT₁ (le_max_right _ _)
  have hCE : C₁ ≤ E := le_max_left _ _
  have hTE : T₁ ≤ E := le_max_right _ _
  have hb : ∀ᶠ n : ℕ in atTop, 3 ≤ upperThreshold c n := by
    filter_upwards [tendsto_ncLog.eventually_ge_atTop 3,
      tendsto_ncLogLog.eventually_ge_atTop 0] with n hn hnll
    rw [upperThreshold_eq]
    nlinarith [mul_nonneg hc.le hnll]

  have habs := eventually_lowerThreshold_ge_one (c := c)
  have hnB : ∀ n : ℕ, M * B (n - 1) = 2 * Real.sqrt ((n - 1 : ℕ) : ℝ) := by
    intro n
    dsimp [M, B]
    change (2 / σ) * (σ * Real.sqrt ((n - 1 : ℕ) : ℝ)) = _
    field_simp [hσ.ne']
  have hs (n : ℕ) (hn : 2 ≤ n) :
      Real.sqrt n ≤ 2 * Real.sqrt ((n - 1 : ℕ) : ℝ) := by
    have hle : (n : ℝ) ≤ 4 * (n - 1 : ℕ) := by
      have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
      norm_num [Nat.cast_sub (show 1 ≤ n by omega)]
      linarith
    have hs4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← hs4, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_le_sqrt hle
  have hbM : ∀ᶠ n : ℕ in atTop, 2 ≤ n → upperThreshold c n + 1 ≤ M * B (n - 1) := by
    filter_upwards [eventually_upperThreshold_le_sqrt, eventually_ge_atTop 2] with n hn hn2
    intro h2
    rw [hnB]
    exact hn.trans (hs n h2)
  have hcoeff : ∀ᶠ n : ℕ in atTop, 2 ≤ n → M * B (n - 1) ≤ ((n - 1 : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop 5] with n hn
    intro _
    rw [hnB]
    have hsquare : Real.sqrt ((n - 1 : ℕ) : ℝ) ^ 2 = ((n - 1 : ℕ) : ℝ) :=
      Real.sq_sqrt (by positivity)
    have hnreal : (4 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 4 ≤ n - 1 by omega)
    nlinarith [sq_nonneg (Real.sqrt ((n - 1 : ℕ) : ℝ) - 2),
      Real.sqrt_nonneg ((n - 1 : ℕ) : ℝ)]
  have hJsqrt : ∀ᶠ n : ℕ in atTop, 2 ≤ n → Real.sqrt n ≤ M * B (n - 1) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    intro h2
    rw [hnB]
    exact hs n h2
  refine ⟨D * E * U + E * U + E + D * E * Q,
    min (C₂ * L / 2) 1, by positivity, by positivity, ?_⟩
  filter_upwards [hcomp, hUpper, hLower, hCutoff, hb, habs, hbM, hcoeff, hJsqrt,
    eventually_ge_atTop 2] with n hDcomp hUp hLow hCut hbN haN hbMN hcoefN hsqrtN hn
  intro hn2
  have hn0 : n ≠ 0 := by omega
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hn2q : 2 ≤ q + 1 := hn2
  have hq : 1 ≤ q := by omega
  have hn1q : 1 ≤ q + 1 := by omega
  simp only [Nat.succ_eq_add_one, Nat.cast_add_one, Nat.add_sub_cancel] at hDcomp hUp hLow hCut hbN haN hbMN hcoefN hsqrtN hn hn2 hn0
  let _ : IsProbabilityMeasure (rootModifiedCondSize uniformTreeRootOffspring.toMeasure
    uniformTreeOrdinaryOffspring.toMeasure (q + 1)) :=
    isProbabilityMeasure_rootModifiedCondSize _ _ hDcomp.1
  have hbN' := hbMN hn2q
  have hcoefN' := hcoefN hn2q
  have hsqrtN' := hsqrtN hn2q
  have hhigh (J : ℕ) :
      (rootModifiedCondSize uniformTreeRootOffspring.toMeasure
        uniformTreeOrdinaryOffspring.toMeasure (q + 1)).real {T | J < degree T} ≤
        D * (E * (q + 1 : ℕ) * uniformTreeOrdinaryOffspring.toMeasure.real (Set.Ici (J + 1))) := by
    have hh := (htree (q + 1) (J + 1) (by omega) (by omega)).2
    have hoh := ordinary_high_le q J
    rw [shapeMaxDegreeEvent_eq] at hoh
    calc
      _ ≤ D * _ := hDcomp.2 {T | J < degree T}
      _ ≤ D * ((bienaymeLaw uniformTreeOrdinaryOffspring.toMeasure)[|sizeEvent (q + 1)]).real
          (PlaneTree.toLocallyFinite '' {t : PlaneTree | t.maxDegree ∈ Set.Ici (J + 1)}) :=
        mul_le_mul_of_nonneg_left hoh hD.le
      _ ≤ D * (E * (q + 1 : ℕ) * uniformTreeOrdinaryOffspring.toMeasure.real (Set.Ici (J + 1))) := by
        apply mul_le_mul_of_nonneg_left _ hD.le
        apply hh.trans
        gcongr
        rfl
  constructor
  · rw [uniform_upper_eq hn2q (b := upperThreshold c (q + 1) - 1)]
    let k := ⌈upperThreshold c (q + 1) - 1⌉₊
    let R := E * (q + 1 : ℕ) * uniformTreeOrdinaryOffspring.toMeasure.real (Set.Ici k)
    have hR : 0 ≤ R := by positivity
    have hsplit := root_max_bound_of_joint q (k - 1) (Set.Ici ⌈upperThreshold c (q + 1) - 1⌉₊) hR hDcomp.1 (fun j => by
      by_cases hj : 1 ≤ j.1
      · have hjk : (j.1 : ℝ) ≤ M * B q := by
          calc
            (j.1 : ℝ) ≤ (k - 1 : ℕ) := by exact_mod_cast j.is_le
            _ ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
            _ ≤ M * B q := by
              have hb0 : 0 ≤ upperThreshold c (q + 1) - 1 := by linarith
              have hklt : (k : ℝ) < upperThreshold c (q + 1) := by
                dsimp [k]
                calc
                  (⌈upperThreshold c (q + 1) - 1⌉₊ : ℝ) <
                      upperThreshold c (q + 1) - 1 + 1 := Nat.ceil_lt_add_one hb0
                  _ = upperThreshold c (q + 1) := by ring
              have hk_le : (k : ℝ) ≤ upperThreshold c (q + 1) := hklt.le
              linarith
        have hjq : j.1 ≤ q := by
          have hh : (j.1 : ℝ) ≤ M * B q := hjk
          have hh' := hh.trans hcoefN'
          exact_mod_cast hh'
        have hh4 := (h4 q k hq (by dsimp [k]; omega) j.1 hj hjk
          (forest_size_ne_zero j.1 q hj hjq)).2
        exact (root_joint_le q j.1 (Set.Ici k) (Set.Ici k) (fun d hd => by
          change k ≤ max j.1 d at hd
          change k ≤ d at ⊢
          have hjk' : j.1 < k := by
            have hk1 : 1 ≤ k := Nat.ceil_pos.mpr (by linarith)
            have hjfin := j.is_le
            omega
          omega)).trans
          (mul_le_mul_of_nonneg_left (hh4.trans (by
            dsimp [R]
            gcongr
            omega)) measureReal_nonneg)
      · have hj0 : j.1 = 0 := by omega
        simp only [hj0]
        calc
          _ ≤ (rootModifiedCondSize uniformTreeRootOffspring.toMeasure
              uniformTreeOrdinaryOffspring.toMeasure (q + 1)).real {T | degree T = 0} :=
            measureReal_mono Set.inter_subset_left
          _ = 0 := root_degree_zero q
          _ ≤ _ := by positivity)
    have herror := hhigh (k - 1)
    have hk1 : 1 ≤ k := Nat.ceil_pos.mpr (by linarith)
    rw [Nat.sub_add_cancel hk1] at herror
    have hRupper : R ≤ E * U / Real.logb 3 (q + 1) ^ c := by
      dsimp [R]
      calc
        E * (q + 1 : ℕ) * uniformTreeOrdinaryOffspring.toMeasure.real (Set.Ici k) =
            E * ((q + 1 : ℕ) * uniformTreeOrdinaryOffspring.toMeasure.real (Set.Ici k)) := by ring
        _ ≤ E * (U / Real.logb 3 (q + 1) ^ c) :=
          (by simpa only [Nat.cast_add_one] using mul_le_mul_of_nonneg_left hUp hE.le)
        _ = E * U / Real.logb 3 (q + 1) ^ c := by ring
    have hfirst : (rootModifiedCondSize uniformTreeRootOffspring.toMeasure
        uniformTreeOrdinaryOffspring.toMeasure (q + 1)).real
        (shapeMaxDegreeEvent (Set.Ici k)) ≤ D * R + R := by
      simpa only [k] using hsplit.trans (add_le_add herror (le_refl R))
    have hbound : D * R + R ≤ (D * E * U + E * U + E + D * E * Q) /
        Real.logb 3 (q + 1) ^ c := by
      calc
        D * R + R ≤ D * (E * U / Real.logb 3 (q + 1) ^ c) +
            E * U / Real.logb 3 (q + 1) ^ c :=
          add_le_add (mul_le_mul_of_nonneg_left hRupper hD.le) hRupper
        _ = (D * E * U + E * U) / Real.logb 3 (q + 1) ^ c := by ring
        _ ≤ _ := by
          have hp : 0 < Real.logb 3 (q + 1) ^ c := Real.rpow_pos_of_pos
            (Real.logb_pos (by norm_num) (by exact_mod_cast hn2q)) _
          apply div_le_div_of_nonneg_right _ hp.le
          calc
            D * E * U + E * U ≤ D * E * U + E * U + (E + D * E * Q) :=
              le_add_of_nonneg_right (by positivity)
            _ = D * E * U + E * U + E + D * E * Q := by ring
    simp only [k] at hfirst ⊢
    simpa only [Nat.succ_eq_add_one, Nat.cast_add_one] using hfirst.trans hbound
  · rw [uniform_lower_eq hn2q (show 0 ≤ lowerThreshold c (q + 1) by linarith [haN])]
    norm_num [Nat.succ_eq_add_one]
    let k := ⌊lowerThreshold c (q + 1)⌋₊ + 1
    let J := ⌊Real.sqrt (q + 1 : ℕ)⌋₊
    let R := E * Real.exp (-C₂ * q * uniformTreeOrdinaryOffspring.toMeasure.real (Set.Ici k))
    have hR : 0 ≤ R := by positivity
    have hsplit := root_max_bound_of_joint q J (Set.Iic ⌊lowerThreshold c (q + 1)⌋₊) hR hDcomp.1 (fun j => by
      by_cases hj : 1 ≤ j.1
      · have hjM : (j.1 : ℝ) ≤ M * B q := by
          calc
            (j.1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast j.is_le
            _ ≤ Real.sqrt (q + 1 : ℕ) := Nat.floor_le (Real.sqrt_nonneg _)
            _ ≤ M * B q := by simpa only [Nat.cast_add_one] using hsqrtN'
        have hjq : j.1 ≤ q := by
          have hh := hjM.trans hcoefN'
          exact_mod_cast hh
        have hk1 : 1 ≤ k - 1 := by
          dsimp [k]
          have hk0 : 1 ≤ ⌊lowerThreshold c (q + 1)⌋₊ :=
            Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ lowerThreshold c (q + 1) by exact_mod_cast haN)
          omega
        have hh4 := (h4 q (k - 1) hq (by omega) j.1 hj hjM
          (forest_size_ne_zero j.1 q hj hjq)).1
        have hh4' : ((forestLaw uniformTreeOrdinaryOffspring j.1)[|{F | forestSize F = q}]).real
            {F | forestMaxDegree F ∈ Set.Iic (k - 1)} ≤
            C₁ * Real.exp (-C₂ * q * uniformTreeOrdinaryOffspring.toMeasure.real (Set.Ici k)) := by
          have hkk : k - 1 + 1 = k := Nat.sub_add_cancel (show 1 ≤ k by omega)
          rw [hkk] at hh4
          simpa only [Set.mem_Iic] using hh4
        exact (root_joint_le q j.1 (Set.Iic ⌊lowerThreshold c (q + 1)⌋₊) (Set.Iic (k - 1)) (by
          intro d hd
          simp only [Set.mem_ofPred_eq, Set.mem_Iic] at hd ⊢
          have hdd := (le_max_right j.1 d).trans hd
          dsimp [k]
          exact hdd)).trans
          (mul_le_mul_of_nonneg_left (hh4'.trans (by
            dsimp [R]
            exact mul_le_mul_of_nonneg_right hCE (Real.exp_nonneg _))) measureReal_nonneg)
      · have hj0 : j.1 = 0 := by omega
        simp only [hj0]
        calc
          _ ≤ (rootModifiedCondSize uniformTreeRootOffspring.toMeasure
              uniformTreeOrdinaryOffspring.toMeasure (q + 1)).real {T | degree T = 0} :=
            measureReal_mono Set.inter_subset_left
          _ = 0 := root_degree_zero q
          _ ≤ _ := by positivity)
    have herror := hhigh J
    have hcut0 := hCut
    have hcut : (q + 1 : ℕ) * uniformTreeOrdinaryOffspring.toMeasure.real
        (Set.Ici (J + 1)) * Real.exp (Real.logb 3 (q + 1) ^ c) ≤ Q := by
      simpa only [J, Nat.cast_add_one] using hcut0
    have herror' : D * (E * (q + 1 : ℕ) * uniformTreeOrdinaryOffspring.toMeasure.real
        (Set.Ici (J + 1))) ≤ D * E * Q * Real.exp (-Real.logb 3 (q + 1) ^ c) := by
      have he : 0 < Real.exp (Real.logb 3 (q + 1) ^ c) := Real.exp_pos _
      have hh : (q + 1 : ℕ) * uniformTreeOrdinaryOffspring.toMeasure.real (Set.Ici (J + 1)) ≤
          Q / Real.exp (Real.logb 3 (q + 1) ^ c) := (le_div_iff₀ he).mpr hcut
      calc
        D * (E * (q + 1 : ℕ) * uniformTreeOrdinaryOffspring.toMeasure.real (Set.Ici (J + 1))) =
            D * E * ((q + 1 : ℕ) * uniformTreeOrdinaryOffspring.toMeasure.real (Set.Ici (J + 1))) := by ring
        _ ≤ D * E * (Q / Real.exp (Real.logb 3 (q + 1) ^ c)) :=
          mul_le_mul_of_nonneg_left hh (by positivity)
        _ = _ := by rw [div_eq_mul_inv, ← Real.exp_neg]; ring
    have htail : L / 2 * Real.logb 3 (q + 1) ^ c ≤
        q * uniformTreeOrdinaryOffspring.toMeasure.real (Set.Ici k) := by
      have hqreal : (q + 1 : ℕ) / 2 ≤ (q : ℝ) := by
        push_cast
        linarith
      have hl' : L * Real.logb 3 (q + 1) ^ c ≤ (q + 1 : ℕ) *
          uniformTreeOrdinaryOffspring.toMeasure.real (Set.Ici k) := by
        simpa only [k, Nat.cast_add_one] using hLow
      have ht : 0 ≤ uniformTreeOrdinaryOffspring.toMeasure.real (Set.Ici k) := measureReal_nonneg
      have hl0 : 0 ≤ Real.logb 3 (q + 1) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast hn1q)
      calc
        L / 2 * Real.logb 3 (q + 1) ^ c =
            (L * Real.logb 3 (q + 1) ^ c) / 2 := by ring
        _ ≤ ((q + 1 : ℕ) * uniformTreeOrdinaryOffspring.toMeasure.real (Set.Ici k)) / 2 :=
          div_le_div_of_nonneg_right hl' (by norm_num)
        _ ≤ q * uniformTreeOrdinaryOffspring.toMeasure.real (Set.Ici k) := by
          exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by
            nlinarith [mul_le_mul_of_nonneg_right hqreal ht])
    have hR' : R ≤ E * Real.exp (-(C₂ * L / 2) * Real.logb 3 (q + 1) ^ c) := by
      dsimp [R]
      apply mul_le_mul_of_nonneg_left _ hE.le
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left htail hC₂.le
      nlinarith
    refine hsplit.trans (add_le_add (herror.trans herror') hR' |>.trans ?_)
    have hm1 : min (C₂ * L / 2) 1 ≤ C₂ * L / 2 := min_le_left _ _
    have hm2 : min (C₂ * L / 2) 1 ≤ 1 := min_le_right _ _
    have hlog : 0 ≤ Real.logb 3 (q + 1) ^ c :=
      Real.rpow_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn1q)) _
    have he1 : Real.exp (-(C₂ * L / 2) * Real.logb 3 (q + 1) ^ c) ≤
        Real.exp (-min (C₂ * L / 2) 1 * Real.logb 3 (q + 1) ^ c) := by
      exact Real.exp_le_exp.mpr (by
        simpa only [neg_mul, one_mul] using neg_le_neg (mul_le_mul_of_nonneg_right hm1 hlog))
    have he2 : Real.exp (-Real.logb 3 (q + 1) ^ c) ≤
        Real.exp (-min (C₂ * L / 2) 1 * Real.logb 3 (q + 1) ^ c) := by
      exact Real.exp_le_exp.mpr (by
        simpa only [neg_mul, one_mul] using neg_le_neg (mul_le_mul_of_nonneg_right hm2 hlog))
    have hbig : D * E * Q * Real.exp (-Real.logb 3 (q + 1) ^ c) +
          E * Real.exp (-(C₂ * L / 2) * Real.logb 3 (q + 1) ^ c) ≤
        D * E * Q * Real.exp (-min (C₂ * L / 2) 1 * Real.logb 3 (q + 1) ^ c) +
          E * Real.exp (-min (C₂ * L / 2) 1 * Real.logb 3 (q + 1) ^ c) :=
      add_le_add (mul_le_mul_of_nonneg_left he2 (by positivity))
        (mul_le_mul_of_nonneg_left he1 hE.le)
    refine hbig.trans ?_
    have hc : D * E * Q + E ≤ D * E * U + E * U + E + D * E * Q := by
      calc
        D * E * Q + E ≤ D * E * Q + E + (D * E * U + E * U) :=
          le_add_of_nonneg_right (by positivity)
        _ = D * E * U + E * U + E + D * E * Q := by ring
    simpa only [neg_mul, add_mul] using
      mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)

private theorem uniformNoncrossingProb_mono {n : ℕ} {A B : Set (NoncrossingTree n)} (h : A ⊆ B) :
    uniformNoncrossingProb A ≤ uniformNoncrossingProb B := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast Set.ncard_le_ncard h (Set.toFinite B))
    (Nat.cast_nonneg _)

private theorem uniformNoncrossingProb_le_one {n : ℕ} (A : Set (NoncrossingTree n)) :
    uniformNoncrossingProb A ≤ 1 :=
  (uniformNoncrossingProb_mono (Set.subset_univ A)).trans (div_self_le_one _)

/-- The two bounds for every `n ≥ 2`, with the upper threshold lowered by one. -/
private theorem rooted_bounds {c : ℝ} (hc : 0 < c) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (n : ℕ) (hn : 2 ≤ n),
      uniformNoncrossingProb {θ : NoncrossingTree n |
          upperThreshold c n - 1 ≤ rootedMaxDegree (by omega) θ} ≤ C₁ / Real.logb 3 n ^ c ∧
        uniformNoncrossingProb {θ : NoncrossingTree n |
          (rootedMaxDegree (by omega) θ : ℝ) ≤ lowerThreshold c n} ≤
            C₁ * Real.exp (-C₂ * Real.logb 3 n ^ c) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, h⟩ := eventually_rooted_bounds hc
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  set K : ℝ := Real.logb 3 ((N : ℝ) + 2) ^ c with hK
  have hKpos : 0 < K := Real.rpow_pos_of_pos
    (Real.logb_pos (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) N])) _
  have hE : 0 < Real.exp (C₂ * K) := Real.exp_pos _
  refine ⟨C₁ + K + Real.exp (C₂ * K), C₂, by positivity, hC₂, fun n hn => ?_⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.logb 3 n := Real.logb_pos (by norm_num) (by linarith)
  have hL : 0 < Real.logb 3 n ^ c := Real.rpow_pos_of_pos hlog _
  rcases le_or_gt N n with hNn | hNn
  · obtain ⟨h1, h2⟩ := hN n hNn hn
    exact ⟨h1.trans (div_le_div_of_nonneg_right (by linarith) hL.le),
      h2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))⟩
  · have hLK : Real.logb 3 n ^ c ≤ K := by
      have hcast : (n : ℝ) ≤ N := by exact_mod_cast hNn.le
      exact Real.rpow_le_rpow hlog.le
        (Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)) hc.le
    refine ⟨(uniformNoncrossingProb_le_one _).trans ?_, (uniformNoncrossingProb_le_one _).trans ?_⟩
    · rw [le_div_iff₀ hL]
      linarith
    · calc (1 : ℝ) ≤ Real.exp (C₂ * K) * Real.exp (-C₂ * Real.logb 3 n ^ c) := by
            rw [← Real.exp_add]
            exact Real.one_le_exp (by nlinarith [mul_le_mul_of_nonneg_left hLK hC₂.le])
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)

end Theorem20

open Theorem20 in
/-- Proof of Theorem 20 for the maximum outdegree. -/
theorem theorem20_proof {c : ℝ} (hc : 0 < c) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (n : ℕ) (hn : 2 ≤ n),
      uniformNoncrossingProb {θ : NoncrossingTree n | Real.logb 3 n + Real.logb 3 (Real.logb 3 n) +
          c * Real.logb 3 (Real.logb 3 n) ≤ rootedMaxDegree (by omega) θ} ≤ C₁ / Real.logb 3 n ^ c ∧
        uniformNoncrossingProb {θ : NoncrossingTree n | (rootedMaxDegree (by omega) θ : ℝ) ≤ Real.logb 3 n +
          Real.logb 3 (Real.logb 3 n) - c * Real.logb 3 (Real.logb 3 n)} ≤
            C₁ * Real.exp (-C₂ * Real.logb 3 n ^ c) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, h⟩ := rooted_bounds hc
  refine ⟨C₁, C₂, hC₁, hC₂, fun n hn => ⟨?_, ?_⟩⟩
  · refine (uniformNoncrossingProb_mono fun θ hθ => ?_).trans (h n hn).1
    rw [Set.mem_ofPred_eq, ← upperThreshold_def] at hθ
    rw [Set.mem_ofPred_eq]
    linarith
  · refine (uniformNoncrossingProb_mono fun θ hθ => ?_).trans (h n hn).2
    rwa [Set.mem_ofPred_eq, ← lowerThreshold_def] at hθ

open Theorem20 in
/-- Proof of Theorem 20 for the maximum degree of the graph. -/
theorem theorem20_graph_proof {c : ℝ} (hc : 0 < c) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ n : ℕ, 2 ≤ n →
      uniformNoncrossingProb {θ : NoncrossingTree n | Real.logb 3 n + Real.logb 3 (Real.logb 3 n) +
          c * Real.logb 3 (Real.logb 3 n) ≤ graphMaxDegree θ} ≤ C₁ / Real.logb 3 n ^ c ∧
        uniformNoncrossingProb {θ : NoncrossingTree n | (graphMaxDegree θ : ℝ) ≤ Real.logb 3 n +
          Real.logb 3 (Real.logb 3 n) - c * Real.logb 3 (Real.logb 3 n)} ≤
            C₁ * Real.exp (-C₂ * Real.logb 3 n ^ c) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, h⟩ := rooted_bounds hc
  refine ⟨C₁, C₂, hC₁, hC₂, fun n hn => ⟨?_, ?_⟩⟩
  · refine (uniformNoncrossingProb_mono fun θ hθ => ?_).trans (h n hn).1
    rw [Set.mem_ofPred_eq, ← upperThreshold_def] at hθ
    rw [Set.mem_ofPred_eq]
    have hle : (graphMaxDegree θ : ℝ) ≤ rootedMaxDegree (by omega) θ + 1 := by
      exact_mod_cast graphMaxDegree_le_rootedMaxDegree_add_one hn θ
    linarith
  · refine (uniformNoncrossingProb_mono fun θ hθ => ?_).trans (h n hn).2
    rw [Set.mem_ofPred_eq, ← lowerThreshold_def] at hθ
    rw [Set.mem_ofPred_eq]
    have hle : (rootedMaxDegree (by omega) θ : ℝ) ≤ graphMaxDegree θ := by
      exact_mod_cast rootedMaxDegree_le_graphMaxDegree (by omega) θ
    exact hle.trans hθ

end StableBGWTailBounds
