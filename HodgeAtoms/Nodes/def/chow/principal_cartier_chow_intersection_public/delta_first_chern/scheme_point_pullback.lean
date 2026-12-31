module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans

/-! # The modules of a stack module on two compatible scheme charts -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `q : Y → C` and `p : Z → D` be charts of stacks, `i : C → D`, and `f : Y → Z` a map of schemes
with `q ≫ i = f ≫ p`. For a finite locally free module `B` on `D`, the pullback along `f` of the module
of `p^* B` on `Z` is the module of `q^* i^* B` on `Y`. -/
theorem stackFiniteLocallyFree_schemePoint_pullback {C D : StackInGroupoids.{u}} {Y Z : Scheme.{u}}
    (i : StackInGroupoids.Hom C D) (p : StackInGroupoids.Hom (schemeStack Z) D)
    (q : StackInGroupoids.Hom (schemeStack Y) C) (f : Y ⟶ Z)
    (h : q.vcomp i = (schemeStackMap f).vcomp p) (B : StackFiniteLocallyFreeModule D) :
    Nonempty ((Scheme.Modules.pullback f).obj
        ((stackFiniteLocallyFree_pullback p B).pullback ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩).obj ≅
      ((stackFiniteLocallyFree_pullback q (stackFiniteLocallyFree_pullback i B)).pullback
        ⟨Y, ⟨⟨𝟙 Y⟩⟩⟩).obj) := by
  let ZS := (schemeStack Z).toSchPseudofunctor
  let idZ : ZS.obj ⟨op Z⟩ := ⟨⟨𝟙 Z⟩⟩
  let idY : (schemeStack Y).toSchPseudofunctor.obj ⟨op Y⟩ := ⟨⟨𝟙 Y⟩⟩
  let fY : ZS.obj ⟨op Y⟩ := ⟨⟨𝟙 Y ≫ f⟩⟩
  let fZ : ZS.obj ⟨op Y⟩ := ⟨⟨f ≫ 𝟙 Z⟩⟩
  have h1 : fZ = fY :=
    congrArg (fun g : Y ⟶ Z => (⟨⟨g⟩⟩ : ZS.obj ⟨op Y⟩))
      ((Category.comp_id f).trans (Category.id_comp f).symm)
  have h2 : (p.app ⟨op Y⟩).toFunctor.obj fY =
      (i.app ⟨op Y⟩).toFunctor.obj ((q.app ⟨op Y⟩).toFunctor.obj idY) :=
    (congrArg (fun m : StackInGroupoids.Hom (schemeStack Y) D =>
      (m.app ⟨op Y⟩).toFunctor.obj idY) h).symm
  let a : (⟨Y, fZ⟩ : ZS.CoGrothendieck) ⟶ ⟨Z, idZ⟩ :=
    Pseudofunctor.CoGrothendieck.cartesianLift (F := ZS) idZ f
  let e : (FiniteLocallyFreeSheaf.pullback f).obj
      ((stackFiniteLocallyFree_pullback p B).pullback ⟨Z, idZ⟩) ≅
        (stackFiniteLocallyFree_pullback p B).pullback ⟨Y, fZ⟩ :=
    stackFiniteLocallyFree_trans (stackFiniteLocallyFree_pullback p B) a
  let e₁ : (stackFiniteLocallyFree_pullback p B).pullback ⟨Y, fZ⟩ ≅
      (stackFiniteLocallyFree_pullback p B).pullback ⟨Y, fY⟩ :=
    eqToIso (congrArg (β := FiniteLocallyFreeSheaf Y) (fun v : ZS.obj ⟨op Y⟩ =>
      (stackFiniteLocallyFree_pullback p B).pullback (⟨Y, v⟩ : ZS.CoGrothendieck)) h1)
  let e₂ : B.pullback ⟨Y, (p.app ⟨op Y⟩).toFunctor.obj fY⟩ ≅
      B.pullback ⟨Y, (i.app ⟨op Y⟩).toFunctor.obj ((q.app ⟨op Y⟩).toFunctor.obj idY)⟩ :=
    eqToIso (congrArg (β := FiniteLocallyFreeSheaf Y) (fun v : D.toSchPseudofunctor.obj ⟨op Y⟩ =>
      B.pullback (⟨Y, v⟩ : D.toSchPseudofunctor.CoGrothendieck)) h2)
  exact ⟨eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f _).symm ≪≫
    (ObjectProperty.ι _).mapIso (e ≪≫ e₁ ≪≫ e₂)⟩

end HodgeAtoms.Stack
