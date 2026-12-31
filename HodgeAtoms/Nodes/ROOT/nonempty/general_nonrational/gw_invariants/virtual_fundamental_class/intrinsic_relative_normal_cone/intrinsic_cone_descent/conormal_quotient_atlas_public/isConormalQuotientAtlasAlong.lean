module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.conormalTranslationQuotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe u


/-- The given map to the translation quotient is a fibrewise equivalence and sends
the conormal atlas to the trivial torsor chart. -/
@[blueprint "conormal_quotient_atlas_along"]
structure isConormalQuotientAtlasAlong {U : Scheme.{u}} {I V : QuasicoherentSheaf U}
    (d : I ⟶ V) (Q : StackOver U)
    (atlas : (schemeStack ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X.left).toSchPseudofunctor ⟶
      Q.X.toSchPseudofunctor)
    (φ : StackOver.Hom Q (conormalTranslationQuotient d)) : Prop where
  fiberwiseEquiv : φ.left.IsFiberwiseEquiv
  overBase : Nonempty ((atlas ≫ φ.left) ≫ (conormalTranslationQuotient d).toBase ≅
    schemeStackMap ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X.hom)
  trivialTorsor :
    let G := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X
    let C := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X
    letI := conormalTranslationGrpObjAdapter V
    letI := conormalTranslationAction d
    letI : IsAffineHom G.hom :=
      ((relativeSpec U).obj (op ((symmetricAlgebra U).obj V))).prop
    let a := atlas ≫ φ.left
    ∀ (T : Over U) (x : T ⟶ C),
      let point : (schemeStack C.left).toSchPseudofunctor.obj ⟨op T.left⟩ := ⟨⟨x.left⟩⟩
      ∃ (trivial : QuotientStackObj G C T) (e : trivial.E ≅ G ⊗ T),
        trivial.π = e.hom ≫ CartesianMonoidalCategory.snd G T ∧
        γ[G, trivial.E] ≫ e.hom =
          MonoidalCategory.tensorHom (𝟙 G) e.hom ≫ (α_ G G T).inv ≫
            MonoidalCategory.tensorHom μ[G] (𝟙 T) ∧
        trivial.eps = e.hom ≫ MonoidalCategory.tensorHom (𝟙 G) x ≫ γ[G, C] ∧
        Nonempty ((a.app ⟨op T.left⟩).toFunctor.obj point ≅
          HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.mk T.hom trivial)

end HodgeAtoms.Stack
