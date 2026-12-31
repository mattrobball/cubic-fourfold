module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Picard
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.OfflineLineSectionDivisor

/-- For a nonzero global section of an invertible sheaf on a smooth connected projective
complex variety, its native Weil divisor: at every codimension-one point its coefficient is
the order of the local scalar of the section in any local generator of the sheaf. The
coefficient is independent of the generator, and the native Weil-divisor carrier gives finite
support; `lineBundleSectionDivisor_coeff` states the coefficient and independence equations,
and `lineBundleSectionDivisor_effective` states effectivity. The construction chooses a dense
trivialization at the generic point. Its Cartier divisor has the inverse basis equation, so
adding the principal divisor of the section's rational function gives the local scalar
equation. -/
@[blueprint "def.line_bundle_section_divisor"]
noncomputable def lineBundleSectionDivisor
    {d : ℕ} {X : Over (Spec ↧ℂ)}
    [IsProjective X.hom] [SmoothOfRelativeDimension d X.hom]
    [ConnectedSpace X.left]
    (M : X.left.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X.left M]
    (s : Γ(M, ⊤)) (hs : s ≠ 0) :
    TauCeti.AlgebraicGeometry.SchemeWeilDivisor X.left := by
  letI : AlgebraicGeometry.IsNoetherian X.left :=
    AlgebraicGeometry.isNoetherian_of_isProjective X
  letI : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := d) (f := X.hom)
  letI : ∀ x : X.left, IsRegularLocalRing (X.left.presheaf.stalk x) :=
    fun x => TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth X.hom x
  letI : AlgebraicGeometry.IsIntegral X.left :=
    TauCeti.AlgebraicGeometry.isIntegral_of_connected_of_isRegularLocalRing_stalk X.left
  let U : X.left.Opens := Classical.choose (TauCeti.SheafOfModules.exists_dense_open_trivialization M)
  have hdata := Classical.choose_spec (TauCeti.SheafOfModules.exists_dense_open_trivialization M)
  let hU : Dense (U : Set X.left) := hdata.2.1
  let e : SheafOfModules.free (R := X.left.ringCatSheaf.over U) PUnit ≅ M.over U :=
    Classical.choice hdata.2.2
  let f : X.left.functionField := Scheme.Modules.rationalFunction M e hU ⊤ s
  have hf : f ≠ 0 := by
    intro hzero
    exact hs ((Scheme.Modules.rationalFunction_eq_zero_iff M e hU ⊤ s).mp hzero)
  let g : X.left.functionFieldˣ := Units.mk0 f hf
  let E := Classical.choose
    (Scheme.Modules.exists_cartierDivisor_restrict_eq M e hU)
  exact (E + TauCeti.AlgebraicGeometry.Scheme.principalCartierDivisor X.left g).toWeilDivisor

/-- For every codimension-one point, the coefficient of the native section divisor is the
order of the local scalar of the section in any local generator of the invertible sheaf.
The equality for two arbitrary local trivializations at the same point states explicitly
that this coefficient, and hence the order, is independent of the choice of generator. -/
@[blueprint "def.line_bundle_section_divisor.coefficient_order"]
theorem lineBundleSectionDivisor_coeff
    {k : ℕ} {X : Over (Spec ↧ℂ)}
    [IsProjective X.hom] [SmoothOfRelativeDimension (k + 1) X.hom]
    [ConnectedSpace X.left] [AlgebraicGeometry.IsNoetherian X.left] [Smooth X.hom]
    [∀ x : X.left, IsRegularLocalRing (X.left.presheaf.stalk x)]
    [AlgebraicGeometry.IsIntegral X.left]
    (M : X.left.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X.left M]
    (s : Γ(M, ⊤)) (hs : s ≠ 0)
    (V₁ : X.left.Opens) [Nonempty V₁]
    (t₁ : SheafOfModules.free (R := X.left.ringCatSheaf.over V₁) PUnit ≅ M.over V₁)
    (V₂ : X.left.Opens) [Nonempty V₂]
    (t₂ : SheafOfModules.free (R := X.left.ringCatSheaf.over V₂) PUnit ≅ M.over V₂)
    (y : TauCeti.AlgebraicGeometry.CodimensionOnePoint X.left)
    (hy₁ : (y : X.left) ∈ V₁) (hy₂ : (y : X.left) ∈ V₂) :
    TauCeti.AlgebraicGeometry.WeilDivisor.coeff
        (lineBundleSectionDivisor (d := k + 1) M s hs) y =
      X.left.ord
        (X.left.germToFunctionField V₁
          (Scheme.Modules.trivializationCoordinate M t₁ (𝟙 V₁)
            (M.presheaf.map (homOfLE (show V₁ ≤ (⊤ : X.left.Opens) from le_top)).op s))) y ∧
      X.left.ord
        (X.left.germToFunctionField V₁
          (Scheme.Modules.trivializationCoordinate M t₁ (𝟙 V₁)
            (M.presheaf.map (homOfLE (show V₁ ≤ (⊤ : X.left.Opens) from le_top)).op s))) y =
      X.left.ord
        (X.left.germToFunctionField V₂
          (Scheme.Modules.trivializationCoordinate M t₂ (𝟙 V₂)
            (M.presheaf.map (homOfLE (show V₂ ≤ (⊤ : X.left.Opens) from le_top)).op s))) y := by
  letI : AlgebraicGeometry.IsNoetherian X.left :=
    AlgebraicGeometry.isNoetherian_of_isProjective X
  letI : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := k + 1) (f := X.hom)
  letI : ∀ x : X.left, IsRegularLocalRing (X.left.presheaf.stalk x) :=
    fun x => TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth X.hom x
  letI : AlgebraicGeometry.IsIntegral X.left :=
    TauCeti.AlgebraicGeometry.isIntegral_of_connected_of_isRegularLocalRing_stalk X.left
  let U : X.left.Opens :=
    Classical.choose (TauCeti.SheafOfModules.exists_dense_open_trivialization M)
  have hdata := Classical.choose_spec (TauCeti.SheafOfModules.exists_dense_open_trivialization M)
  let hU : Dense (U : Set X.left) := hdata.2.1
  let e : SheafOfModules.free (R := X.left.ringCatSheaf.over U) PUnit ≅ M.over U :=
    Classical.choice hdata.2.2
  let f : X.left.functionField := Scheme.Modules.rationalFunction M e hU ⊤ s
  have hf : f ≠ 0 := by
    intro hzero
    exact hs ((Scheme.Modules.rationalFunction_eq_zero_iff M e hU ⊤ s).mp hzero)
  let g : X.left.functionFieldˣ := Units.mk0 f hf
  let E := Classical.choose
    (Scheme.Modules.exists_cartierDivisor_restrict_eq M e hU)
  have hEData := Classical.choose_spec
    (Scheme.Modules.exists_cartierDivisor_restrict_eq M e hU)
  let P := TauCeti.AlgebraicGeometry.Scheme.principalCartierDivisor X.left g
  have hdiv : lineBundleSectionDivisor (d := k + 1) M s hs = (E + P).toWeilDivisor := by
    rfl
  have hcoeff_at (V : X.left.Opens) [Nonempty V]
      (t : SheafOfModules.free (R := X.left.ringCatSheaf.over V) PUnit ≅ M.over V)
      (hy : (y : X.left) ∈ V) :
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff
          (lineBundleSectionDivisor (d := k + 1) M s hs) y =
        X.left.ord
          (X.left.germToFunctionField V
            (Scheme.Modules.trivializationCoordinate M t (𝟙 V)
              (M.presheaf.map (homOfLE (show V ≤ (⊤ : X.left.Opens) from le_top)).op s))) y := by
    let q : Γ(M, V) :=
      M.presheaf.map (homOfLE (show V ≤ (⊤ : X.left.Opens) from le_top)).op s
    let coord : Γ(X.left, V) :=
      Scheme.Modules.trivializationCoordinate M t (𝟙 V) q
    let a : X.left.functionField := X.left.germToFunctionField V coord
    let b : X.left.functionFieldˣ :=
      Scheme.Modules.trivializationGeneratorRationalUnit M e hU t
    let u : X.left.functionFieldˣ := Additive.toMul (-Additive.ofMul b + Additive.ofMul g)
    have hE : E |_ V = TauCeti.AlgebraicGeometry.Scheme.rationalUnitClass X.left V
        (-Additive.ofMul b) :=
      hEData V t
    have hP : P |_ V = TauCeti.AlgebraicGeometry.Scheme.rationalUnitClass X.left V
        (Additive.ofMul g) := by
      change (TauCeti.AlgebraicGeometry.Scheme.principalCartierDivisor X.left g) |_ V = _
      rw [Scheme.principalCartierDivisor_eq_rationalUnitClass]
      exact TauCeti.AlgebraicGeometry.Scheme.rationalUnitClass_restrict X.left
        (U := ⊤) (V := V)
        (show V ≤ (⊤ : X.left.Opens) from le_top) (Additive.ofMul g)
    have hLocal : (E + P) |_ V =
        TauCeti.AlgebraicGeometry.Scheme.rationalUnitClass X.left V (Additive.ofMul u) := by
      calc
        _ = E |_ V + P |_ V :=
          map_add ((TauCeti.AlgebraicGeometry.Scheme.cartierDivisorSheaf X.left).obj.map
            (homOfLE (show V ≤ (⊤ : X.left.Opens) from le_top)).op).hom E P
        _ = TauCeti.AlgebraicGeometry.Scheme.rationalUnitClass X.left V (-Additive.ofMul b) +
              TauCeti.AlgebraicGeometry.Scheme.rationalUnitClass X.left V (Additive.ofMul g) :=
            by rw [hE, hP]
        _ = TauCeti.AlgebraicGeometry.Scheme.rationalUnitClass X.left V
              (-Additive.ofMul b + Additive.ofMul g) :=
          (map_add (TauCeti.AlgebraicGeometry.Scheme.rationalUnitClass X.left V) _ _).symm
        _ = TauCeti.AlgebraicGeometry.Scheme.rationalUnitClass X.left V
              (Additive.ofMul u) := by rfl
    have hsection : q = coord • M.presheaf.map (𝟙 V).op
        (Scheme.Modules.trivializationGenerator M t) :=
      AlgebraicGeometry.Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
        M t (𝟙 V) q
    have hgen :
        Scheme.Modules.rationalFunction M e hU V
          (M.presheaf.map (𝟙 V).op (Scheme.Modules.trivializationGenerator M t)) =
          (b : X.left.functionField) := by
      calc
        _ = Scheme.Modules.rationalFunction M e hU V
              (Scheme.Modules.trivializationGenerator M t) :=
          Scheme.Modules.rationalFunction_map M e hU (𝟙 V)
            (Scheme.Modules.trivializationGenerator M t)
        _ = _ := (Scheme.Modules.coe_trivializationGeneratorRationalUnit M e hU t).symm
    have hrestrict : Scheme.Modules.rationalFunction M e hU V q = f := by
      dsimp [q, f]
      exact Scheme.Modules.rationalFunction_map M e hU
        (homOfLE (show V ≤ (⊤ : X.left.Opens) from le_top)) s
    have hrat : f = a * (b : X.left.functionField) := by
      calc
        f = Scheme.Modules.rationalFunction M e hU V q := hrestrict.symm
        _ = Scheme.Modules.rationalFunction M e hU V
              (coord • M.presheaf.map (𝟙 V).op
                (Scheme.Modules.trivializationGenerator M t)) :=
          congrArg (Scheme.Modules.rationalFunction M e hU V) hsection
        _ = X.left.germToFunctionField V coord *
              Scheme.Modules.rationalFunction M e hU V
                (M.presheaf.map (𝟙 V).op (Scheme.Modules.trivializationGenerator M t)) :=
          Scheme.Modules.rationalFunction_smul M e hU V coord _
        _ = a * (b : X.left.functionField) := by rw [hgen]
    have hu : (u : X.left.functionField) = a := by
      change ((-Additive.ofMul b + Additive.ofMul g).toMul : X.left.functionFieldˣ) = a
      simp only [toMul_add, toMul_neg, toMul_ofMul, Units.val_mul,
        Units.val_inv_eq_inv_val]
      rw [show (g : X.left.functionField) = f from rfl]
      change (b : X.left.functionField)⁻¹ * f = a
      rw [hrat]
      field_simp [Units.ne_zero b] <;> ring
    have hcoeffRaw : TauCeti.AlgebraicGeometry.WeilDivisor.coeff
        (E + P).toWeilDivisor y = X.left.ord (u : X.left.functionField) y :=
      TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord
        (E + P) y hy u hLocal.symm
    calc
      TauCeti.AlgebraicGeometry.WeilDivisor.coeff
          (lineBundleSectionDivisor (d := k + 1) M s hs) y =
          TauCeti.AlgebraicGeometry.WeilDivisor.coeff (E + P).toWeilDivisor y := by
        exact congrArg (fun D => TauCeti.AlgebraicGeometry.WeilDivisor.coeff D y) hdiv
      _ = X.left.ord (u : X.left.functionField) y := hcoeffRaw
      _ = X.left.ord a y := by rw [hu]
  have hcoeff₁ := hcoeff_at V₁ t₁ hy₁
  have hcoeff₂ := hcoeff_at V₂ t₂ hy₂
  exact ⟨hcoeff₁, hcoeff₁.symm.trans hcoeff₂⟩

/-- The native Weil divisor of a nonzero regular section is effective in the smooth connected
projective complex variety context. -/
@[blueprint "def.line_bundle_section_divisor.effectivity"]
theorem lineBundleSectionDivisor_effective
    {d : ℕ} {X : Over (Spec ↧ℂ)}
    [IsProjective X.hom] [SmoothOfRelativeDimension d X.hom]
    [ConnectedSpace X.left]
    (M : X.left.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X.left M]
    (s : Γ(M, ⊤)) (hs : s ≠ 0) :
    0 ≤ lineBundleSectionDivisor (d := d) M s hs := by
  let : AlgebraicGeometry.IsNoetherian X.left :=
    AlgebraicGeometry.isNoetherian_of_isProjective X
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth (n := d) (f := X.hom)
  let : ∀ x : X.left, IsRegularLocalRing (X.left.presheaf.stalk x) :=
    fun x => TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth X.hom x
  let : AlgebraicGeometry.IsIntegral X.left :=
    TauCeti.AlgebraicGeometry.isIntegral_of_connected_of_isRegularLocalRing_stalk X.left
  rw [TauCeti.AlgebraicGeometry.WeilDivisor.nonneg_iff]
  intro y
  have key :
      ∀ (U : X.left.Opens) (hU : Dense (U : Set X.left))
        (e : SheafOfModules.free (R := X.left.ringCatSheaf.over U) PUnit ≅ M.over U)
        (hf : Scheme.Modules.rationalFunction M e hU ⊤ s ≠ 0)
        (E : TauCeti.AlgebraicGeometry.Scheme.CartierDivisor X.left),
        (∀ (V : X.left.Opens) [Nonempty V]
          (t : SheafOfModules.free (R := X.left.ringCatSheaf.over V) PUnit ≅ M.over V),
            TopCat.Presheaf.restrictOpen E V =
              TauCeti.AlgebraicGeometry.Scheme.rationalUnitClass X.left V
                (-Additive.ofMul
                  (Scheme.Modules.trivializationGeneratorRationalUnit M e hU t))) →
        0 ≤ TauCeti.AlgebraicGeometry.WeilDivisor.coeff
          (E + TauCeti.AlgebraicGeometry.Scheme.principalCartierDivisor X.left
              (Units.mk0 (Scheme.Modules.rationalFunction M e hU ⊤ s) hf)).toWeilDivisor y := by
    intro U hU e hf E hE
    let g : X.left.functionFieldˣ :=
      Units.mk0 (Scheme.Modules.rationalFunction M e hU ⊤ s) hf
    obtain ⟨V, t, hyV⟩ := Scheme.Modules.exists_mem_trivialization M (y : X.left)
    have : Nonempty V := ⟨⟨(y : X.left), hyV⟩⟩
    let u : X.left.functionFieldˣ :=
      Scheme.Modules.trivializationGeneratorRationalUnit M e hU t
    let sV : Γ(M, V) :=
      M.presheaf.map (homOfLE (show V ≤ (⊤ : X.left.Opens) from le_top)).op s
    obtain ⟨r, hr⟩ :=
      Scheme.Modules.exists_rationalFunction_eq_mul M e hU t (𝟙 V) sV
    have hcoord : ((g * u⁻¹ : X.left.functionFieldˣ) : X.left.functionField) =
        X.left.germToFunctionField V r := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
      rw [← Scheme.Modules.rationalFunction_map M e hU
        (homOfLE (show V ≤ (⊤ : X.left.Opens) from le_top)) s]
      have hsV : M.presheaf.map
          (homOfLE (show V ≤ (⊤ : X.left.Opens) from le_top)).op s = sV := rfl
      rw [hsV]
      rw [hr, mul_assoc, mul_inv_cancel₀ (Units.ne_zero u), mul_one]
    have hEV : TopCat.Presheaf.restrictOpen E V =
        TauCeti.AlgebraicGeometry.Scheme.rationalUnitClass X.left V (-Additive.ofMul u) :=
      hE V t
    have hloc : TauCeti.AlgebraicGeometry.Scheme.rationalUnitClass X.left V
          (Additive.ofMul (g * u⁻¹)) =
        TopCat.Presheaf.restrictOpen
          (E + TauCeti.AlgebraicGeometry.Scheme.principalCartierDivisor X.left g) V := by
      rw [show Additive.ofMul (g * u⁻¹) = Additive.ofMul g + -Additive.ofMul u from rfl, map_add]
      rw [← hEV, ← TauCeti.AlgebraicGeometry.Scheme.principalCartierDivisor_restrict]
      have hadd : TopCat.Presheaf.restrictOpen
            (E + TauCeti.AlgebraicGeometry.Scheme.principalCartierDivisor X.left g) V =
          TopCat.Presheaf.restrictOpen E V +
            TopCat.Presheaf.restrictOpen
              (TauCeti.AlgebraicGeometry.Scheme.principalCartierDivisor X.left g) V := by
        simp only [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict, map_add]
      rw [hadd, add_comm]
    rw [TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord
      (E + TauCeti.AlgebraicGeometry.Scheme.principalCartierDivisor X.left g)
      y hyV (g * u⁻¹) hloc]
    rw [hcoord]
    exact TauCeti.AlgebraicGeometry.Scheme.ord_germToFunctionField_nonneg r hyV
  unfold lineBundleSectionDivisor
  dsimp only
  exact key _ _ _ _ _
    (Classical.choose_spec (Scheme.Modules.exists_cartierDivisor_restrict_eq _ _ _))

open TauCeti.AlgebraicGeometry.Scheme.CartierDivisor in
/-- The chosen Cartier representative of a section divisor has the class of its line bundle. -/
@[blueprint "def.line_bundle_section_divisor.cartier_picard_lift"]
theorem lineBundleSectionDivisor_cartier_picard_lift
    {d : ℕ} {X : Over (Spec ↧ℂ)}
    [IsProjective X.hom] [SmoothOfRelativeDimension d X.hom]
    [ConnectedSpace X.left] [AlgebraicGeometry.IsNoetherian X.left] [AlgebraicGeometry.IsIntegral X.left]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left)
    (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) :
    ∃ D : TauCeti.AlgebraicGeometry.Scheme.CartierDivisor X.left,
      D.toWeilDivisor = lineBundleSectionDivisor (d := d) L.obj s hs ∧
        D.toLineBundleClass = TauCeti.AlgebraicGeometry.LineBundleClass.mk L := by
  have lift
      (U : X.left.Opens) (hU : Dense (U : Set X.left))
      (e : SheafOfModules.free (R := X.left.ringCatSheaf.over U) PUnit ≅ L.obj.over U)
      (E : TauCeti.AlgebraicGeometry.Scheme.CartierDivisor X.left)
      (hE : ∀ (V : X.left.Opens) [Nonempty V]
        (t : SheafOfModules.free (R := X.left.ringCatSheaf.over V) PUnit ≅ L.obj.over V),
          E |_ V = TauCeti.AlgebraicGeometry.Scheme.rationalUnitClass X.left V
            (-Additive.ofMul (Scheme.Modules.trivializationGeneratorRationalUnit L.obj e hU t)))
      (g : X.left.functionFieldˣ) :
      ∃ D : TauCeti.AlgebraicGeometry.Scheme.CartierDivisor X.left,
        D.toWeilDivisor = (E + TauCeti.AlgebraicGeometry.Scheme.principalCartierDivisor X.left g).toWeilDivisor ∧
          D.toLineBundleClass = TauCeti.AlgebraicGeometry.LineBundleClass.mk L := by
    refine ⟨E + TauCeti.AlgebraicGeometry.Scheme.principalCartierDivisor X.left g, rfl, ?_⟩
    rw [toLineBundleClass_add, toLineBundleClass_principalCartierDivisor, mul_one]
    exact toLineBundleClass_eq_mk_iff.mpr ⟨(isoSheafOfRestrictEq hE).symm⟩
  unfold lineBundleSectionDivisor
  dsimp only
  exact lift _ _ _ _ (Classical.choose_spec (Scheme.Modules.exists_cartierDivisor_restrict_eq _ _ _)) _

end HodgeAtoms.OfflineLineSectionDivisor

end
