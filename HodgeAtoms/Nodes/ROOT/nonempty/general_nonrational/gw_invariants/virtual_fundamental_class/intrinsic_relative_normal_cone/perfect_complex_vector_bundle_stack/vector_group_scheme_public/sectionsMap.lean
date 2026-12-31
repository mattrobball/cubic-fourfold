module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.AffineSpace
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.FunctorOfPoints
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme_public.sections

/-!
# The vector group scheme `V(F)` of a finite locally free module

`V(F) = Spec_X Sym(F^∨)` is Tau Ceti's geometric total space `totalSpaceScheme X`; `V(u)` is
`Spec Sym(u^∨)`, its map; `𝕍(F)` is the presheaf `(g : T' → T) ↦
Γ(T', g^*F)` on `Sch/T`, with `Γ(T', g^*F)` written `Hom(g^*𝒪_T, g^*F)` so that its
restriction maps are Mathlib's `Pseudofunctor.presheafHom` for the pullback pseudofunctor.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry Scheme.AffineZariskiSite
open TauCeti.AlgebraicGeometry (totalSpaceScheme)
open scoped TensorProduct

universe u

namespace HodgeAtoms.VectorGroupScheme

variable {X : Scheme.{0}}









/-- `𝕍(u) : 𝕍(F) ⟶ 𝕍(G)`, `s ↦ g^*u ∘ s`, that is `Γ(T', g^*u)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.sections_map"]
def sectionsMap {F G : X.Modules} (u : F ⟶ G) : sections F ⟶ sections G where
  app T := ↾fun s => s ≫ (Scheme.Modules.pullback T.unop.hom).map u
  naturality {T₁ T₂} p := by
    -- The naturality square for `Pseudofunctor.presheafHom` of any pseudofunctor `P`, stated with
    -- `P`'s own pull-back functors and whole presheaf maps, so that the instance below matches it
    -- without element-wise unfolding of `Scheme.Modules.pullback`.
    have key : ∀ (P : Pseudofunctor (LocallyDiscrete Scheme.{0}ᵒᵖ) Cat.{0, 1}) {S : Scheme.{0}}
        (M N N' : P.obj (.mk (op S))) (v : N ⟶ N') {T₁ T₂ : (Over S)ᵒᵖ} (p : T₁ ⟶ T₂),
        (P.presheafHom M N).map p ≫
          (↾fun s => s ≫ (P.map (.toLoc T₂.unop.hom.op)).toFunctor.map v :
            (P.presheafHom M N).obj T₂ ⟶ (P.presheafHom M N').obj T₂) =
        (↾fun s => s ≫ (P.map (.toLoc T₁.unop.hom.op)).toFunctor.map v :
            (P.presheafHom M N).obj T₁ ⟶ (P.presheafHom M N').obj T₁) ≫
          (P.presheafHom M N').map p := by
      intro P S M N N' v T₁ T₂ p
      refine ConcreteCategory.hom_ext _ _ fun s => ?_
      change Pseudofunctor.LocallyDiscreteOpToCat.pullHom s p.unop.left T₂.unop.hom T₂.unop.hom ≫
          (P.map (.toLoc T₂.unop.hom.op)).toFunctor.map v =
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom
          (s ≫ (P.map (.toLoc T₁.unop.hom.op)).toFunctor.map v) p.unop.left T₂.unop.hom T₂.unop.hom
      simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, Functor.map_comp, Category.assoc]
      congr 2
      simp [Cat.Hom.comp_toFunctor]
    exact key (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) (𝟙_ X.Modules) F G u p

-- Retired node (ledger RETIRE onto GrothendieckTopology.over (Scheme.fppfTopology.over (Spec ℂ)) T; user "No delete. Retire.", Nov 11 2026): kept, unused.




/-! The point description is split into the identification of the two section presheaves and the
finite locally free duality that turns sections into functionals. -/










end HodgeAtoms.VectorGroupScheme
