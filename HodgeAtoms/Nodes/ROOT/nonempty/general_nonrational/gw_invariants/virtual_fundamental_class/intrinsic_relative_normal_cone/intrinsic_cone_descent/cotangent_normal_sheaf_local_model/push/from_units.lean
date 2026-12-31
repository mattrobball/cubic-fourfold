module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.both

public section
open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped MonObj CartesianMonoidalCategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem conormalAtlasMarks_of_push {U V : Scheme.{0}}
    {E H : QuasicoherentSheaf U} {E' H' : QuasicoherentSheaf V}
    (d : E ⟶ H) (d' : E' ⟶ H') (h : V ⟶ U)
    (a : ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.left)
    (c : ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X.left)
    (g : (conormalTranslationQuotient d').X.toSchPseudofunctor ⟶
      (conormalTranslationQuotient d).X.toSchPseudofunctor)
    (hH' : Scheme.Modules.isFiniteLocallyFree V H'.obj)
    (p : conormalQuotientTransitionModel d d' h a c g) :
    ConormalAtlasMarks d d' h a c g hH' := by
  let _ := conormalTranslationGrpObjAdapter H'
  let _ := conormalTranslationAction d'
  let _ := conormalTranslationGrpObjAdapter H
  let _ := conormalTranslationAction d
  constructor
  intro A' C' A D P Q base B atlas J W z s
  refine ⟨fun j => (s j).left ≫ p.unit (z j), ?_, ?_, ?_⟩
  · intro j
    exact (Category.assoc _ _ _).trans (congrArg ((s j).left ≫ ·) (p.overProjection (z j)))
  · intro j
    exact (Category.assoc _ _ _).trans (congrArg ((s j).left ≫ ·) (p.overCone (z j)))
  · intro src dst
    have hd {j k : J} (f : z j ⟶ z k) :
        dst j f = (src j f).left ≫ p.unit (z k) := by
      change ((s j).left ≫ p.unit (z j)) ≫ (normalQuotientCarrierMap (Q.map f)).left =
        (s j ≫ normalQuotientCarrierMap (P.map f)).left ≫ p.unit (z k)
      exact (Category.assoc _ _ _).trans
        ((congrArg ((s j).left ≫ ·) (p.naturality f).symm).trans
          (Category.assoc (s j).left (normalQuotientCarrierMap (P.map f)).left _).symm)
    constructor
    · intro j k f l hf
      rw [hd, hf, Over.comp_left, Category.assoc]
    · intro j k f l v hf
      obtain ⟨v₀, e₀, hv, he, hw⟩ := p.equivariant (z k) (W j) v (l ≫ s k)
      refine ⟨v₀, e₀, hv, ?_, ?_⟩
      · rw [he, Over.comp_left, Category.assoc]
      · rw [hd, hf]
        exact hw

end HodgeAtoms.Stack
