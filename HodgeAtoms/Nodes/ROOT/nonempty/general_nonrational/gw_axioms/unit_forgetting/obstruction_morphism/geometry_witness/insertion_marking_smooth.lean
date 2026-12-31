module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_stable_family»
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.universal_stable_marked_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.Stack.transport
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.stable_marking_configuration_fibres

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- Forgetting m auxiliary markings on one universal stable chart is
representable and smooth of relative dimension m. -/
@[blueprint "HodgeAtoms.Stack.insertion_marking_smooth"]
theorem insertion_marking_smooth (S : Scheme.{u}) (n : ℕ) :
    let F := prestableCurveStack n S
    ∀ (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
      (hS : F.IsStack (Scheme.fppfTopology.over S)),
      let B := StackOver.ofSlice F hG hS
      ∀ (m : ℕ), 3 ≤ n + m → ∀ (M : Over S)
        (q : StackInGroupoids.Hom (schemeStack M.left) B.X),
        (LocallyOfFinitePresentation M.hom ∧
          homOfStrongTrans (q.vcomp B.toBase) = yoneda.map M.hom ∧
          ∃ U : universalStableMarkedCurve M (n + m),
            let D := (markedCurveFamilies n).obj ⟨op M.left⟩
            let z := (q.app ⟨op M.left⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (M.left ⟶ M.left)) from ⟨⟨𝟙 _⟩⟩)
            let z' : F.obj ⟨op (Over.mk (SliceExtension.g z))⟩ :=
              (SliceExtension.base_eq z).symm ▸ z.1.fiber
            let C := ((ShrinkHoms.inverse D).obj z').obj.of
            ∃ e : yoneda.obj U.family.obj.of.obj.curve.total ≅ C.space.left.obj,
              e.hom ≫ C.space.hom.hom = yoneda.map U.family.obj.of.obj.curve.toBase ∧
              ∀ i : Fin n,
                yoneda.map (U.family.obj.of.obj.curve.marking (Fin.castAdd m i)) ≫ e.hom =
                  (C.marking i).hom) →
        IsRepresentableWith (HoldsViaSome (@SmoothOfRelativeDimension m)) q := by
  intro F hG hS B m hm M q hM
  have hFib := stableMarkingConfigurationFibres_single S n hG hS m hm M q hM
  rw [isRepresentableWith_iff]
  refine ⟨fun b => (schemeStack M.left).isGroupoid b, fun b => B.X.isGroupoid b, ?_⟩
  intro T t'
  let xB : B.X.toSchPseudofunctor.obj ⟨op T⟩ :=
    (t'.app ⟨op T⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
  let g : T ⟶ S := SliceExtension.g xB
  let x : F.obj ⟨op (Over.mk g)⟩ :=
    (SliceExtension.base_eq xB).symm ▸ xB.1.fiber
  obtain ⟨t, ⟨ht⟩, R, hRsm, _⟩ := hFib (Over.mk g) x
  have hη : SliceExtension.mk (F := F) g x = xB := SliceExtension.mk_eta xB
  let tHom : (schemeStack T).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := t
  let qmHom : (schemeStack M.left).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor := q
  let σ₀ : tHom ≅ t' :=
    (StackInGroupoids.yonedaEquiv T B.X).fullyFaithfulFunctor.preimageIso
      (ht ≪≫ eqToIso hη)
  let ρ : qmHom ≫ 𝟙 B.X.toSchPseudofunctor ≅ qmHom := Bicategory.rightUnitor qmHom
  let σ : tHom ≫ 𝟙 B.X.toSchPseudofunctor ≅ t' := Bicategory.rightUnitor tHom ≪≫ σ₀
  let R' : SpaceRep q t' :=
    spaceRep_transport ρ σ (fun _ => Functor.FullyFaithful.id _) R
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).mp hRsm
  refine ⟨R', (holdsViaSome_iff_exists R'.toBase).mpr ⟨π, ?_⟩⟩
  exact hπ

end HodgeAtoms.Stack
