module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas

/-!
# Points of the atlas of a quotient stack
-/

public section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped MonObj

namespace HodgeAtoms.Stack

/-- The atlas `P ⟶ [P/G]` sends a point `p` of `P` to a torsor over its source which has a section
whose image in `P` is `p`. -/
@[blueprint "quotient_atlas_map_point"]
theorem quotientAtlasMap_point {S : Scheme.{u}} (G P : Over S) [GrpObj G] [IsAffineHom G.hom]
    [Smooth G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] [ModObj G P] {T : Scheme.{u}}
    (p : T ⟶ P.left) :
    ∃ (x : QuotientStackObj G P (Over.mk (p ≫ P.hom))) (s : Over.mk (p ≫ P.hom) ⟶ x.E),
      s ≫ x.π = 𝟙 _ ∧ s ≫ x.eps = Over.homMk p rfl ∧
        ((quotientAtlasMap G P).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk p)) =
          SliceExtension.mk (F := quotientSlice G P) (p ≫ P.hom) x := by
  let f : Over.mk (p ≫ P.hom) ⟶ Over.mk P.hom := Over.homMk p rfl
  let s₀ : P ⟶ G ⊗ P := CartesianMonoidalCategory.lift (toUnit P ≫ η[G]) (𝟙 P)
  obtain ⟨hs₀π, hs₀ε⟩ := (trivialTorsor_isFppfGTorsor G P).2.2
  obtain ⟨s, h1, h2⟩ := pullbackObj_section (T := P) f (quotientTrivialObj G P) (f ≫ s₀)
    ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) hs₀π).trans (Category.comp_id f)))
  refine ⟨_, s, h1, h2.trans ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·) hs₀ε).trans
    (Category.comp_id f))), ?_⟩
  exact (pullObj_mk (F := quotientSlice G P) (w₁ := P.hom) f (quotientTrivialObj G P)).symm

end HodgeAtoms.Stack
