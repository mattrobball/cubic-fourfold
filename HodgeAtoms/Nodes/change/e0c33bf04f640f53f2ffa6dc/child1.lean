module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Simplicial

namespace HodgeAtoms

/-- Change-of-coefficients map on singular cohomology induced by ℤ → ℝ. -/
@[blueprint "change.e0c33bf04f640f53f2ffa6dc.child1"]
noncomputable def singularCohomologyChangeOfCoefficientsIntToReal (T : TopCat.{0}) (n : ℕ) :
    AlgebraicTopology.Singular.Cohomology ℤ T n →+
      AlgebraicTopology.Singular.Cohomology ℝ T n := by
  classical
  let CZ := AlgebraicTopology.Singular.SingularChainComplex ℤ T
  let CR := AlgebraicTopology.Singular.SingularChainComplex ℝ T
  let S := TopCat.toSSet.obj T
  let ιZ : ∀ {m : ℕ}, S _⦋m⦌ → (ModuleCat.of ℤ ℤ ⟶ CZ.X m) :=
    fun σ => SSet.ιChainComplex (R := ModuleCat.of ℤ ℤ) S σ
  let ιR : ∀ {m : ℕ}, S _⦋m⦌ → (ModuleCat.of ℝ ℝ ⟶ CR.X m) :=
    fun σ => SSet.ιChainComplex (R := ModuleCat.of ℝ ℝ) S σ
  let hom0 : ∀ m : ℕ, Module.Dual ℤ (CZ.X m) → Module.Dual ℝ (CR.X m) := fun m f =>
    (Sigma.desc (fun σ : S _⦋m⦌ =>
      ModuleCat.ofHom (LinearMap.mulRight ℝ ((f ((ιZ σ).hom 1) : ℤ) : ℝ))) :
        CR.X m ⟶ ModuleCat.of ℝ ℝ).hom
  have extR : ∀ (m : ℕ) (h h' : Module.Dual ℝ (CR.X m)),
      (∀ σ : S _⦋m⦌, h ((ιR σ).hom 1) = h' ((ιR σ).hom 1)) → h = h' := by
    intro m h h' H
    have : (ModuleCat.ofHom h : CR.X m ⟶ ModuleCat.of ℝ ℝ) = ModuleCat.ofHom h' := by
      apply SSet.chainComplex_hom_ext
      intro σ
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      exact H σ
    exact congrArg ModuleCat.Hom.hom this
  have hom0_val : ∀ (m : ℕ) (f : Module.Dual ℤ (CZ.X m)) (σ : S _⦋m⦌),
      hom0 m f ((ιR σ).hom 1) = ((f ((ιZ σ).hom 1) : ℤ) : ℝ) := by
    intro m f σ
    change (ιR σ ≫ Sigma.desc (fun σ : S _⦋m⦌ =>
      (ModuleCat.ofHom (LinearMap.mulRight ℝ ((f ((ιZ σ).hom 1) : ℤ) : ℝ)) :
        ModuleCat.of ℝ ℝ ⟶ ModuleCat.of ℝ ℝ))).hom (1 : ℝ) = _
    erw [Sigma.ι_comp_desc]
    simp
  let e : ∀ m : ℕ, Module.Dual ℤ (CZ.X m) →+ Module.Dual ℝ (CR.X m) := fun m =>
    { toFun := hom0 m
      map_zero' := extR m _ _ (fun σ => by rw [hom0_val]; simp)
      map_add' := fun f f' => extR m _ _ (fun σ => by
        rw [LinearMap.add_apply, hom0_val, hom0_val, hom0_val]; simp) }
  let F := (forget₂ (ModuleCat ℤ) AddCommGrpCat).mapHomologicalComplex (ComplexShape.up ℕ)
  let G := (forget₂ (ModuleCat ℝ) AddCommGrpCat).mapHomologicalComplex (ComplexShape.up ℕ)
  let φ : F.obj (AlgebraicTopology.Singular.SingularCochainComplex ℤ T) ⟶
      G.obj (AlgebraicTopology.Singular.SingularCochainComplex ℝ T) :=
    { f := fun m => AddCommGrpCat.ofHom (e m)
      comm' := by
        intro i j hij
        have hij' : i + 1 = j := hij
        subst hij'
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro f
        apply extR
        intro σ
        change hom0 i f ((CR.d (i + 1) i).hom ((ιR σ).hom 1)) =
          hom0 (i + 1) (f.comp (CZ.d (i + 1) i).hom) ((ιR σ).hom 1)
        symm
        rw [hom0_val]
        have dR : ιR σ ≫ CR.d (i + 1) i =
            ∑ j : Fin (i + 2), ((-1 : ℤ) ^ j.val) • ιR (S.δ j σ) :=
          SSet.ιChainComplex_d S (ModuleCat.of ℝ ℝ) σ
        have dZ : ιZ σ ≫ CZ.d (i + 1) i =
            ∑ j : Fin (i + 2), ((-1 : ℤ) ^ j.val) • ιZ (S.δ j σ) :=
          SSet.ιChainComplex_d S (ModuleCat.of ℤ ℤ) σ
        have hR := congrArg (fun g => g.hom (1 : ℝ)) dR
        have hZ := congrArg (fun g => g.hom (1 : ℤ)) dZ
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum,
          ModuleCat.hom_zsmul, LinearMap.sum_apply,
          LinearMap.smul_apply] at hR hZ
        rw [LinearMap.comp_apply, hZ, hR, map_sum, map_sum]
        simp only [hom0_val, map_zsmul, Int.cast_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [show ∀ (a : ℤ) (g : ℤ →ₗ[ℤ] (CZ.X i)) (y : ℤ), (a • g) y = a • g y from
          fun _ _ _ => rfl, map_zsmul, smul_eq_mul]
        erw [Int.cast_mul]
        push_cast
        ring }
  let iZ := ((AlgebraicTopology.Singular.SingularCochainComplex ℤ T).sc n).mapHomologyIso
    (forget₂ (ModuleCat ℤ) AddCommGrpCat)
  let iR := ((AlgebraicTopology.Singular.SingularCochainComplex ℝ T).sc n).mapHomologyIso
    (forget₂ (ModuleCat ℝ) AddCommGrpCat)
  let coeffMap : AlgebraicTopology.Singular.Cohomology ℤ T n →+
      AlgebraicTopology.Singular.Cohomology ℝ T n :=
    (iZ.inv ≫ HomologicalComplex.homologyMap φ n ≫ iR.hom).hom
  exact coeffMap

end HodgeAtoms
