module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.Stack.transport
import HodgeAtoms.Nodes.def.stack_layer.representable_with.api
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack_public.inclFibre

public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory CategoryTheory.Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.def.stack_layer.slice_extension

/-- A calculation on the standard slice objects suffices for all tests of the
relative dimension of the forgetful chart. -/
theorem prestableMarkingChart_relative {S : Scheme.{0}} {n m : ℕ}
    (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid ((prestableCurveStack n S).obj ⟨T⟩))
    (hS : (prestableCurveStack n S).IsStack (Scheme.fppfTopology.over S))
    {M : Scheme.{0}}
    (q : StackInGroupoids.Hom (schemeStack M) (StackOver.ofSlice (prestableCurveStack n S) hG hS).X)
    (hf : ∀ (T : Over S) (x : (markedCurveStack n).obj ⟨op T.left⟩),
      ∃ t : StackInGroupoids.Hom (schemeStack T.left) (StackOver.ofSlice (prestableCurveStack n S) hG hS).X,
        Nonempty ((t.app ⟨op T.left⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩ ≅
          SliceExtension.mk (F := prestableCurveStack n S) T.hom x) ∧
        ∃ R : SpaceRep q t, HoldsViaSome (@SmoothOfRelativeDimension m) R.toBase) :
    IsRepresentableWith (HoldsViaSome (@SmoothOfRelativeDimension m)) q := by
    let F := prestableCurveStack n S
    let B := StackOver.ofSlice F hG hS
    rw [isRepresentableWith_iff]
    refine ⟨fun b => (schemeStack M).isGroupoid b, fun b => B.X.isGroupoid b, ?_⟩
    intro T t'
    let xB : B.X.toSchPseudofunctor.obj ⟨op T⟩ :=
      (t'.app ⟨op T⟩).toFunctor.obj
        (show ULift.{1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
    let g : T ⟶ S := SliceExtension.g xB
    let x : F.obj ⟨op (Over.mk g)⟩ :=
      (SliceExtension.base_eq xB).symm ▸ xB.1.fiber
    obtain ⟨t, ⟨ht⟩, R, hRsm⟩ := hf (Over.mk g) x
    have hη : SliceExtension.mk (F := F) g x = xB := SliceExtension.mk_eta xB
    let tHom : (schemeStack T).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := t
    let qmHom : (schemeStack M).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := q
    let σ₀ : tHom ≅ t' :=
      (StackInGroupoids.yonedaEquiv T B.X).fullyFaithfulFunctor.preimageIso
        (ht ≪≫ eqToIso hη)
    let ρ : qmHom ≫ 𝟙 B.X.toSchPseudofunctor ≅ qmHom := Bicategory.rightUnitor qmHom
    let σ : tHom ≫ 𝟙 B.X.toSchPseudofunctor ≅ t' := Bicategory.rightUnitor tHom ≪≫ σ₀
    let R' : SpaceRep (q) t' :=
      spaceRep_transport ρ σ (fun _ => Functor.FullyFaithful.id _) R
    exact ⟨R', hRsm⟩

end HodgeAtoms.Stack
