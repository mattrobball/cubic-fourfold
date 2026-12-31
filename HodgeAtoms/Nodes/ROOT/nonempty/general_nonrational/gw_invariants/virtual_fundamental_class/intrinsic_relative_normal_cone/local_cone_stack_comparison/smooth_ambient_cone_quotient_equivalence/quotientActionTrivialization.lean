module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.single_side_slice_action
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsor
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Restrict
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj
import TauCeti.AlgebraicGeometry.Morphisms.Affine.BaseChange

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Cones CategoricalPullback
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry MonObj

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

namespace ConeQuotientSetup

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

/-! ### Group scheme structure on `S.E` over `X` -/

/-- The presheaf of groups `(Over X)ᵒᵖ ⥤ GrpCat.{0}` underlying `S.A`. -/
def grpPresheafA : (Over X)ᵒᵖ ⥤ GrpCat.{0} :=
  ((abelianSheafToGrpSheaf (Scheme.fppfTopology.over X)).obj S.A).obj

/-- Natural isomorphism `yoneda.obj S.E ≅ S.grpPresheafA ⋙ forget GrpCat`. -/
def yonedaEIsoGrpA : yoneda.obj S.E ≅ S.grpPresheafA ⋙ forget GrpCat :=
  (S.tangent ≪≫ S.eA.symm) ≪≫
    NatIso.ofComponents
      (fun W => Equiv.toIso
        (Multiplicative.ofAdd.trans (abelianSheafToGrpSheafObjEquiv S.A W).toEquiv))
      (fun {W₁ W₂} u => by
        ext a
        exact (abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv S.A u
          (Multiplicative.ofAdd a)).symm)

/-- Representation of `S.grpPresheafA ⋙ forget GrpCat` by `S.E`. -/
def repE : (S.grpPresheafA ⋙ forget GrpCat).RepresentableBy S.E :=
  Functor.representableByEquiv.symm S.yonedaEIsoGrpA

/-- Group object structure on `S.E` in `Over X` transported from `S.A`. -/
def grpObjE : GrpObj S.E :=
  GrpObj.ofRepresentableBy S.E S.grpPresheafA S.repE

/-- `S.E` bundled as a group scheme in `Grp (Over X)`. -/
def EGrp : Grp (Over X) :=
  letI : GrpObj S.E := S.grpObjE
  ⟨S.E⟩

/-- Isomorphism of presheaves of groups `yonedaGrpObj S.E ≅ S.grpPresheafA`. -/
def yonedaGrpEIsoA :
    letI : GrpObj S.E := S.grpObjE
    yonedaGrpObj S.E ≅ S.grpPresheafA :=
  yonedaGrpObjIsoOfRepresentableBy S.E S.grpPresheafA S.repE

/-- Pullback of `S.EGrp` along `g : T ⟶ X` as a group scheme in `Grp (Over T)`. -/
def pullbackEGrp {T : Scheme.{0}} (g : T ⟶ X) : Grp (Over T) :=
  (Over.pullback g).mapGrp.obj S.EGrp

lemma pullbackEGrp_smooth {T : Scheme.{0}} (g : T ⟶ X) :
    Smooth (S.pullbackEGrp g).X.hom := by
  have := S.isSmoothE
  change Smooth (pullback.snd S.E.hom g)
  infer_instance

/-! ### Transporting an `A|_{T₀}`-torsor on `(fppf/X)/T₀` to a `G_T`-torsor on `fppf/T` -/

/-- Canonical functor `Over T ⥤ Over (Over.mk g)` sending `W ↦ Over.mk (Over.homMk W.hom rfl)`. -/
abbrev sliceEquivFwd {T : Scheme.{0}} (g : T ⟶ X) : Over T ⥤ Over (Over.mk g) :=
  (Over.mk g).iteratedSliceBackward

instance sliceEquivFwd_isContinuous {T : Scheme.{0}} (g : T ⟶ X) :
    (sliceEquivFwd g).IsContinuous (Scheme.fppfTopology.over T)
      ((Scheme.fppfTopology.over X).over (Over.mk g)) :=
  inferInstanceAs ((Over.mk g).iteratedSliceBackward.IsContinuous
    (Scheme.fppfTopology.over (Over.mk g).left) ((Scheme.fppfTopology.over X).over (Over.mk g)))

instance sliceEquivFwd_isCocontinuous {T : Scheme.{0}} (g : T ⟶ X) :
    (sliceEquivFwd g).IsCocontinuous (Scheme.fppfTopology.over T)
      ((Scheme.fppfTopology.over X).over (Over.mk g)) :=
  inferInstanceAs ((Over.mk g).iteratedSliceBackward.IsCocontinuous
    (Scheme.fppfTopology.over (Over.mk g).left) ((Scheme.fppfTopology.over X).over (Over.mk g)))

/-- The adjunct of a product of two maps into a pulled back object. -/
private lemma homEquiv_symm_mul {T : Scheme.{0}} (g : T ⟶ X) (E : Over X) (m : E ⊗ E ⟶ E)
    (W : Over T) (f₁ f₂ : W ⟶ (Over.pullback g).obj E) :
    ((Over.mapPullbackAdj g).homEquiv W E).symm (CartesianMonoidalCategory.lift f₁ f₂ ≫
        Functor.LaxMonoidal.μ (Over.pullback g) E E ≫ (Over.pullback g).map m) =
      CartesianMonoidalCategory.lift (((Over.mapPullbackAdj g).homEquiv W E).symm f₁)
        (((Over.mapPullbackAdj g).homEquiv W E).symm f₂) ≫ m := by
  rw [← Category.assoc, Adjunction.homEquiv_naturality_right_symm]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [← Adjunction.homEquiv_naturality_right_symm]; simp
  · rw [← Adjunction.homEquiv_naturality_right_symm]; simp

/-- MulEquiv identifying sections of `uliftYonedaGrp (pullbackEGrp g)` over `W : Over T` with
sections of `(abelianSheafToGrpSheaf _).obj (S.A.over (Over.mk g))` over `sliceEquivFwd g W`. -/
def pullbackGrpSectionEquiv {T : Scheme.{0}} (g : T ⟶ X) (W : Over T) :
    ((Scheme.fppfTopology.over T).uliftYonedaGrp.{0}.obj (S.pullbackEGrp g)).obj.obj (op W) ≃*
      ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over (Over.mk g))).obj
        (S.A.over (Over.mk g))).obj.obj (op ((sliceEquivFwd g).obj W)) := by
  letI : GrpObj S.E := S.grpObjE
  let e1 : ((Scheme.fppfTopology.over T).uliftYonedaGrp.{0}.obj (S.pullbackEGrp g)).obj.obj (op W) ≃*
      (W ⟶ (S.pullbackEGrp g).X) :=
    GrothendieckTopology.uliftYonedaGrpObjEquiv (J := Scheme.fppfTopology.over T) (S.pullbackEGrp g) (op W)
  let adj := Over.mapPullbackAdj g
  let e2 : (W ⟶ (S.pullbackEGrp g).X) ≃* ((Over.map g).obj W ⟶ S.E) :=
    { toEquiv := (adj.homEquiv W S.E).symm
      map_mul' := fun f₁ f₂ => homEquiv_symm_mul g S.E (MonObj.mul (X := S.E)) W f₁ f₂ }
  let e3 : ((Over.map g).obj W ⟶ S.E) ≃* S.grpPresheafA.obj (op ((Over.map g).obj W)) :=
    (S.yonedaGrpEIsoA.app (op ((Over.map g).obj W))).groupIsoToMulEquiv
  let e4 : S.grpPresheafA.obj (op ((Over.map g).obj W)) ≃*
      ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over (Over.mk g))).obj
        (S.A.over (Over.mk g))).obj.obj (op ((sliceEquivFwd g).obj W)) :=
    (abelianSheafToGrpSheafObjEquiv S.A (op ((Over.map g).obj W))).symm.trans
      (abelianSheafToGrpSheafObjEquiv (S.A.over (Over.mk g)) (op ((sliceEquivFwd g).obj W)))
  exact (e1.trans e2).trans (e3.trans e4)

lemma pullbackGrpSectionEquiv_map {T : Scheme.{0}} (g : T ⟶ X) {W₁ W₂ : Over T} (u : W₂ ⟶ W₁)
    (a : ((Scheme.fppfTopology.over T).uliftYonedaGrp.{0}.obj (S.pullbackEGrp g)).obj.obj (op W₁)) :
    S.pullbackGrpSectionEquiv g W₂
        (((Scheme.fppfTopology.over T).uliftYonedaGrp.{0}.obj (S.pullbackEGrp g)).obj.map u.op a) =
      ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over (Over.mk g))).obj
        (S.A.over (Over.mk g))).obj.map ((sliceEquivFwd g).map u).op
        (S.pullbackGrpSectionEquiv g W₁ a) := by
  letI : GrpObj S.E := S.grpObjE
  dsimp only [pullbackGrpSectionEquiv, MulEquiv.trans_apply]
  have h1 : GrothendieckTopology.uliftYonedaGrpObjEquiv (S.pullbackEGrp g) (op W₂)
      (((Scheme.fppfTopology.over T).uliftYonedaGrp.{0}.obj (S.pullbackEGrp g)).obj.map u.op a) =
      u ≫ GrothendieckTopology.uliftYonedaGrpObjEquiv (S.pullbackEGrp g) (op W₁) a :=
    GrothendieckTopology.uliftYonedaGrpObjEquiv_map _ u.op a
  rw [h1]
  have h2 : ((Over.mapPullbackAdj g).homEquiv W₂ S.E).symm
      (u ≫ GrothendieckTopology.uliftYonedaGrpObjEquiv (S.pullbackEGrp g) (op W₁) a) =
      (Over.map g).map u ≫ ((Over.mapPullbackAdj g).homEquiv W₁ S.E).symm
        (GrothendieckTopology.uliftYonedaGrpObjEquiv (S.pullbackEGrp g) (op W₁) a) :=
    (Over.mapPullbackAdj g).homEquiv_naturality_left_symm u _
  change (abelianSheafToGrpSheafObjEquiv (S.A.over (Over.mk g)) (op ((sliceEquivFwd g).obj W₂)))
      ((abelianSheafToGrpSheafObjEquiv S.A (op ((Over.map g).obj W₂))).symm
        ((S.yonedaGrpEIsoA.hom.app (op ((Over.map g).obj W₂)))
          (((Over.mapPullbackAdj g).homEquiv W₂ S.E).symm
            (u ≫ GrothendieckTopology.uliftYonedaGrpObjEquiv (S.pullbackEGrp g) (op W₁) a)))) = _
  rw [h2]
  have h3 := congrArg (fun k => k.hom (((Over.mapPullbackAdj g).homEquiv W₁ S.E).symm
      (GrothendieckTopology.uliftYonedaGrpObjEquiv (S.pullbackEGrp g) (op W₁) a)))
    (S.yonedaGrpEIsoA.hom.naturality ((Over.map g).map u).op)
  change (abelianSheafToGrpSheafObjEquiv (S.A.over (Over.mk g)) (op ((sliceEquivFwd g).obj W₂)))
      ((abelianSheafToGrpSheafObjEquiv S.A (op ((Over.map g).obj W₂))).symm
        ((S.yonedaGrpEIsoA.hom.app (op ((Over.map g).obj W₂)))
          ((Over.map g).map u ≫ _))) = _
  rw [show (S.yonedaGrpEIsoA.hom.app (op ((Over.map g).obj W₂))) ((Over.map g).map u ≫
      ((Over.mapPullbackAdj g).homEquiv W₁ S.E).symm
        (GrothendieckTopology.uliftYonedaGrpObjEquiv (S.pullbackEGrp g) (op W₁) a)) =
      S.grpPresheafA.map ((Over.map g).map u).op
        ((S.yonedaGrpEIsoA.hom.app (op ((Over.map g).obj W₁)))
          (((Over.mapPullbackAdj g).homEquiv W₁ S.E).symm
            (GrothendieckTopology.uliftYonedaGrpObjEquiv (S.pullbackEGrp g) (op W₁) a))) from h3]
  obtain ⟨m, hm⟩ := (abelianSheafToGrpSheafObjEquiv S.A (op ((Over.map g).obj W₁))).surjective
    ((S.yonedaGrpEIsoA.hom.app (op ((Over.map g).obj W₁)))
      (((Over.mapPullbackAdj g).homEquiv W₁ S.E).symm
        (GrothendieckTopology.uliftYonedaGrpObjEquiv (S.pullbackEGrp g) (op W₁) a)))
  rw [← hm]
  change (abelianSheafToGrpSheafObjEquiv (S.A.over (Over.mk g)) (op ((sliceEquivFwd g).obj W₂)))
      ((abelianSheafToGrpSheafObjEquiv S.A (op ((Over.map g).obj W₂))).symm
        (((abelianSheafToGrpSheaf (Scheme.fppfTopology.over X)).obj S.A).obj.map
          ((Over.map g).map u).op (abelianSheafToGrpSheafObjEquiv S.A (op ((Over.map g).obj W₁)) m))) =
    ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over (Over.mk g))).obj
        (S.A.over (Over.mk g))).obj.map ((sliceEquivFwd g).map u).op
      (abelianSheafToGrpSheafObjEquiv (S.A.over (Over.mk g)) (op ((sliceEquivFwd g).obj W₁))
        ((abelianSheafToGrpSheafObjEquiv S.A (op ((Over.map g).obj W₁))).symm
          ((S.yonedaGrpEIsoA.hom.app (op ((Over.map g).obj W₁)))
            (((Over.mapPullbackAdj g).homEquiv W₁ S.E).symm
              (GrothendieckTopology.uliftYonedaGrpObjEquiv (S.pullbackEGrp g) (op W₁) a)))))
  rw [← hm, abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv,
    MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  exact (abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv (S.A.over (Over.mk g))
    ((sliceEquivFwd g).map u).op m).symm

/-- Transport an `A|_{Over.mk g}`-torsor on `(fppf/X)/(Over.mk g)` to a `pullbackEGrp g`-torsor
on `fppf/T`. -/
def transportTorsorToOver {T : Scheme.{0}} (g : T ⟶ X)
    (P : Sheaf.Torsor ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over (Over.mk g))).obj
      (S.A.over (Over.mk g)))) :
    Sheaf.Torsor ((Scheme.fppfTopology.over T).uliftYonedaGrp.{0}.obj (S.pullbackEGrp g)) where
  sheaf := (P.restrict (Scheme.fppfTopology.over T) (sliceEquivFwd g)).sheaf
  mulAction W := MulAction.compHom (P.sheaf.obj.obj (op ((sliceEquivFwd g).obj W.unop)))
    (S.pullbackGrpSectionEquiv g W.unop).toMonoidHom
  map_smul {W₁ W₂} u a p := by
    let p' : P.sheaf.obj.obj (op ((sliceEquivFwd g).obj W₁.unop)) := p
    let q' : P.sheaf.obj.obj (op ((sliceEquivFwd g).obj W₂.unop)) :=
      P.sheaf.obj.map ((sliceEquivFwd g).map u.unop).op p'
    exact (P.map_smul ((sliceEquivFwd g).map u.unop).op
      (S.pullbackGrpSectionEquiv g W₁.unop a) p').trans
        (congrArg (fun k : ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over
          (Over.mk g))).obj (S.A.over (Over.mk g))).obj.obj
            (op ((sliceEquivFwd g).obj W₂.unop)) => k • q')
          (S.pullbackGrpSectionEquiv_map g u.unop a).symm)
  coversTop W := (P.restrict (Scheme.fppfTopology.over T) (sliceEquivFwd g)).coversTop W
  bijective W := by
    have hb := P.bijective (op ((sliceEquivFwd g).obj W.unop))
    have he := (S.pullbackGrpSectionEquiv g W.unop).bijective
    exact hb.comp (he.prodMap Function.bijective_id)


end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient

end
