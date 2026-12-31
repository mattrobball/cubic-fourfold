module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Hodge.Filtration
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cohomology.SingularSheafComparison

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace HodgeAtoms.TwistInvariance

/-- Pointwise complex scalar multiplication on raw singular cochains commutes with augmentation
after sheafification and extension to integer degrees. -/
@[blueprint "singular_head_scalar_augmentation"]
theorem exists_singularCochainPresheafScalar
    (X : Over (Spec (CommRingCat.of ℂ))) (z : ℂ) :
    let T : TopCat.{0} := TopCat.of (ComplexPoint X)
    let F := (presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat)
      |>.mapHomologicalComplex (ComplexShape.up ℕ)
    ∃ a : singularCochainPresheafComplex ℂ T ⟶ singularCochainPresheafComplex ℂ T,
      (∀ (k : ℕ) (U : (Opens T)ᵒᵖ) (v : OpenCochains ℂ T U k),
        (a.f k).app U v = z • v) ∧
      fieldScalarComplex ℂ X z ≫ constantsToSingularCochainComplexInt X ℂ =
        constantsToSingularCochainComplexInt X ℂ ≫
          HomologicalComplex.extendMap (F.map a) ComplexShape.embeddingUpNat := by
  intro T F
  let scalar (k : ℕ) :
      singularCochainPresheaf ℂ T k ⟶ singularCochainPresheaf ℂ T k :=
    { app := fun U => AddCommGrpCat.ofHom
        (DistribSMul.toAddMonoidHom (OpenCochains ℂ T U k) z)
      naturality := by
        intro U V i
        let D := (((openSingularChainComplexFunctor ℂ T).map i.unop).f k).hom.dualMap
        have hmap : (singularCochainPresheaf ℂ T k).map i =
            AddCommGrpCat.ofHom D.toAddMonoidHom := by
          let mapAt (P : TopCat.Presheaf AddCommGrpCat T) :
              Σ A B : AddCommGrpCat, A ⟶ B := ⟨P.obj U, P.obj V, P.map i⟩
          have h : mapAt (singularCochainPresheaf ℂ T k) =
              ⟨_, _, AddCommGrpCat.ofHom D.toAddMonoidHom⟩ := by
            simp only [mapAt, singularCochainPresheaf.eq_def, D]
          have h' : (⟨_, (singularCochainPresheaf ℂ T k).map i⟩ :
              Σ B : AddCommGrpCat, (singularCochainPresheaf ℂ T k).obj U ⟶ B) =
              ⟨_, AddCommGrpCat.ofHom D.toAddMonoidHom⟩ :=
            eq_of_heq (Sigma.mk.inj_iff.mp h).2
          exact eq_of_heq (Sigma.mk.inj_iff.mp h').2
        change (singularCochainPresheaf ℂ T k).map i ≫
          AddCommGrpCat.ofHom (DistribSMul.toAddMonoidHom (OpenCochains ℂ T V k) z) =
          AddCommGrpCat.ofHom (DistribSMul.toAddMonoidHom (OpenCochains ℂ T U k) z) ≫
            (singularCochainPresheaf ℂ T k).map i
        rw [hmap]
        exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun v => (D.map_smul z v).symm) }
  let a : singularCochainPresheafComplex ℂ T ⟶ singularCochainPresheafComplex ℂ T :=
    { f := scalar
      comm' := by
        intro i j hij
        obtain rfl : i + 1 = j := hij
        rw [singularCochainPresheafComplex_d]
        apply NatTrans.ext
        funext U
        let D := (((openSingularChainComplexFunctor ℂ T).obj U.unop).d
          (i + 1) i).hom.dualMap
        have hd : (singularCochainCoboundary ℂ T i).app U =
            AddCommGrpCat.ofHom D.toAddMonoidHom := by
          rw [singularCochainCoboundary.eq_def]
        change (scalar i).app U ≫ (singularCochainCoboundary ℂ T i).app U =
          (singularCochainCoboundary ℂ T i).app U ≫ (scalar (i + 1)).app U
        rw [hd]
        exact AddCommGrpCat.hom_ext (AddMonoidHom.ext fun v => D.map_smul z v) }
  refine ⟨a, fun _ _ _ => rfl, ?_⟩
  let G := presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat
  let coeff := (Functor.const (Opens T)ᵒᵖ).map
    (AddCommGrpCat.ofHom (AddMonoidHom.mulLeft z))
  have hzero : coeff ≫ constantsToSingularCochainZero ℂ T =
      constantsToSingularCochainZero ℂ T ≫ a.f 0 := by
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro r
    change ℂ at r
    change constantSingularZeroCochain ℂ T U (z * r) =
      z • constantSingularZeroCochain ℂ T U r
    simp only [constantSingularZeroCochain.eq_def, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mul_smul]
  let single := CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat T)
  have hsheaf :
      single.map (fieldScalarSheaf ℂ X z) ≫ constantsToSingularCochainSheafComplex ℂ T =
        constantsToSingularCochainSheafComplex ℂ T ≫ F.map a := by
    apply (CochainComplex.fromSingle₀Equiv _ _).injective
    apply Subtype.ext
    simp only [CochainComplex.fromSingle₀Equiv_apply_coe,
      constantsToSingularCochainSheafComplex.eq_def]
    change G.map coeff ≫ G.map (constantsToSingularCochainZero ℂ T) =
      G.map (constantsToSingularCochainZero ℂ T) ≫ G.map (a.f 0)
    exact (G.map_comp _ _).symm.trans ((congrArg G.map hzero).trans (G.map_comp _ _))
  rw [fieldScalarComplex.eq_def, constantsToSingularCochainComplexInt.eq_def]
  let extend := fun f : single.obj (TopCat.Sheaf.const T (AddCommGrpCat.of ℂ)) ⟶
      singularCochainSheafComplex ℂ T =>
    HomologicalComplex.extendMap f ComplexShape.embeddingUpNat
  exact (HomologicalComplex.extendMap_comp _ _ ComplexShape.embeddingUpNat).symm.trans
    ((congrArg extend hsheaf).trans (HomologicalComplex.extendMap_comp _ _ _))

end HodgeAtoms.TwistInvariance

end
