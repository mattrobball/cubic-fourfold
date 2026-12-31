module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.AffineSpace
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.FunctorOfPoints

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








/-- `𝕍(F)` on `Sch/X`: `(g : T' → X) ↦ Γ(T', g^*F)`, written `Hom(g^*𝒪_X, g^*F)`; restriction
along `h : T'' → T'` is pull-back by `h` followed by `h^*g^* ≅ (gh)^*` (`Pseudofunctor.presheafHom`
of the pseudofunctor `X ↦ X.Modules` of pull-backs). -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.sections_presheaf"]
abbrev sections (F : X.Modules) : (Over X)ᵒᵖ ⥤ Type where
  obj T := (Scheme.Modules.pullback T.unop.hom).obj (𝟙_ X.Modules) ⟶
    (Scheme.Modules.pullback T.unop.hom).obj F
  map p := ((Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁).presheafHom
    (S := X) (𝟙_ X.Modules) F).map p
  map_id T := ((Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁).presheafHom
    (S := X) (𝟙_ X.Modules) F).map_id T
  map_comp f g := ((Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁).presheafHom
    (S := X) (𝟙_ X.Modules) F).map_comp f g


-- Retired node (ledger RETIRE onto GrothendieckTopology.over (Scheme.fppfTopology.over (Spec ℂ)) T; user "No delete. Retire.", Nov 11 2026): kept, unused.




/-! The point description is split into the identification of the two section presheaves and the
finite locally free duality that turns sections into functionals. -/










end HodgeAtoms.VectorGroupScheme
