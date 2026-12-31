module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Cohomology.SingularComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1.integral_to_rational_sheaf_cochain_presheaf_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1.child1.integral_to_rational_sheaf_cochain_presheaf_map.api

public section

open CategoryTheory Limits TopologicalSpace
open AlgebraicTopology.Singular

/-- Coefficient extension from integral to rational singular cochains is compatible with the
constant-to-cochain map on sheafified singular cochains, and the extension map is characterized
degreewise on every singular simplex. -/
@[blueprint "sheaf_cochain_coefficient_square"]
theorem sheafCochainCoefficientSquare (X : TopCat.{0}) :
    (∀ (n : ℕ) (U : (Opens X)ᵒᵖ) (f : OpenCochains ℤ X U n),
      ((HodgeAtoms.integralToRationalSheafCochainPresheafMap X).f n).app U f =
        let S := TopCat.toSSet.obj ((Opens.toTopCat X).obj U.unop)
        ((Sigma.desc (fun σ : S.obj (Opposite.op ⟨n⟩) =>
          ModuleCat.ofHom (LinearMap.mulRight ℚ
            (Int.cast ((SSet.ιChainComplex (R := ModuleCat.of ℤ ℤ) S σ ≫
              ModuleCat.ofHom f).hom 1)))) :
            (S.chainComplex (ModuleCat.of ℚ ℚ)).X n ⟶ ModuleCat.of ℚ ℚ).hom)) ∧
    (CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat X)).map
          ((TopCat.Sheaf.constantFunctor X).map
            (AddCommGrpCat.ofHom (Int.castRingHom ℚ).toAddMonoidHom)) ≫
        AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex ℚ X =
      AlgebraicTopology.Singular.constantsToSingularCochainSheafComplex ℤ X ≫
        (((presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat).mapHomologicalComplex
          (ComplexShape.up ℕ)).map
            (HodgeAtoms.integralToRationalSheafCochainPresheafMap X)) := by
  let θ := HodgeAtoms.integralToRationalSheafCochainPresheafMap X
  let e (U : (Opens X)ᵒᵖ) (n : ℕ) :
      (OpenChains ℚ X U n ⟶ ModuleCat.of ℚ ℚ) ≃+ OpenCochains ℚ X U n :=
    ModuleCat.homAddEquiv
  constructor
  · intro n U f
    let S := TopCat.toSSet.obj ((Opens.toTopCat X).obj U.unop)
    apply (e U n).symm.injective
    apply SSet.chainComplex_hom_ext (X := S) (R := ModuleCat.of ℚ ℚ)
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    refine (HodgeAtoms.integralToRationalSheafCochainPresheafMap_spec X n U
      (ModuleCat.ofHom f) σ).trans ?_
    let v (τ : S.obj (.op ⟨n⟩)) : ℚ :=
      Int.cast ((S.ιChainComplex (R := ModuleCat.of ℤ ℤ) τ ≫ ModuleCat.ofHom f).hom 1)
    let g (τ : S.obj (.op ⟨n⟩)) : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ :=
      ModuleCat.ofHom (LinearMap.mulRight ℚ (v τ))
    change v σ = (Sigma.ι (fun _ : S.obj (.op ⟨n⟩) => ModuleCat.of ℚ ℚ) σ ≫
      Sigma.desc g).hom 1
    rw [Sigma.ι_comp_desc]
    exact (one_mul (v σ)).symm
  · let c := Int.castRingHom ℚ
    let b := (Functor.const (Opens X)ᵒᵖ).map (AddCommGrpCat.ofHom c.toAddMonoidHom)
    have hzero : constantsToSingularCochainZero ℤ X ≫ θ.f 0 =
        b ≫ constantsToSingularCochainZero ℚ X := by
      apply NatTrans.ext
      funext U
      apply ConcreteCategory.hom_ext
      intro r
      let S := TopCat.toSSet.obj ((Opens.toTopCat X).obj U.unop)
      have hconstant (K : Type) [CommRing K] (s : K) (σ : S.obj (.op ⟨0⟩)) :
          constantSingularZeroCochain K X U s
            ((S.ιChainComplex (R := ModuleCat.of K K) σ).hom 1) = s := by
        have h := congrArg (fun f => f.hom 1)
          (ιChainComplex_comp_simplicialZeroAugmentation K S σ)
        exact (congrArg (s * ·) h).trans (mul_one s)
      apply (e U 0).symm.injective
      apply SSet.chainComplex_hom_ext (X := S) (R := ModuleCat.of ℚ ℚ)
      intro σ
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      exact (HodgeAtoms.integralToRationalSheafCochainPresheafMap_spec X 0 U
        (ModuleCat.ofHom (constantSingularZeroCochain ℤ X U r)) σ).trans
          ((congrArg c (hconstant ℤ r σ)).trans (hconstant ℚ (c r) σ).symm)
    let G := presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat
    have haug (K : Type) [CommRing K] :
        (constantsToSingularCochainSheafComplex K X).f 0 =
          constantsToSingularCochainZeroSheaf K X :=
      CochainComplex.fromSingle₀Equiv_symm_apply_f_zero (C := singularCochainSheafComplex K X)
        (constantsToSingularCochainZeroSheaf K X) (by
          rw [singularCochainSheafComplex_d]
          exact constantsToSingularCochainZeroSheaf_comp_coboundary K X)
    let ψ : singularCochainSheafComplex ℤ X ⟶ singularCochainSheafComplex ℚ X :=
      (G.mapHomologicalComplex (ComplexShape.up ℕ)).map θ
    apply (CochainComplex.fromSingle₀Equiv _ _).injective
    apply Subtype.ext
    change ((CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat X)).map (G.map b)).f 0 ≫
        (constantsToSingularCochainSheafComplex ℚ X).f 0 =
      (constantsToSingularCochainSheafComplex ℤ X).f 0 ≫ ψ.f 0
    rw [CochainComplex.single₀_map_f_zero, haug, haug]
    exact (G.map_comp b (constantsToSingularCochainZero ℚ X)).symm.trans
      ((congrArg G.map hzero.symm).trans (G.map_comp _ _))
