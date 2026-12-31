module

public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.data
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.stage_eval_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.torsor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_is_fppf_g_torsor
import StacksFrontier.CategoryTheory.Sites.InheritedTopology.StackOverMap
import StacksFrontier.AlgebraicGeometry.Spaces.SeparatedTfae

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option linter.style.haveILetI false

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "T" t => Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
local notation "BT" t => quotientStackOver (T t) (Over.mk (𝟙 S))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- An equivariant closed embedding of the torsors of two stable pairs descends to a closed
embedding of the quotients with cartesian square. -/
theorem exists_quotient_inclusion {t : ℕ} {v d : ℤ} (a c : EdidinGrahamStablePair (K := K) t v d)
    (i : a.pair.torsorObject.E ⟶ c.pair.torsorObject.E) [AlgebraicGeometry.IsClosedImmersion i.left]
    (hi : letI := a.pair.torsorObject.act
      letI := c.pair.torsorObject.act
      γ[T t, a.pair.torsorObject.E] ≫ i = ((T t) ◁ i) ≫ γ[T t, c.pair.torsorObject.E]) :
    ∃ j : a.pair.quotient ⟶ c.pair.quotient,
      IsPullback i a.pair.torsorObject.π c.pair.torsorObject.π j ∧ AlgebraicGeometry.IsClosedImmersion j.left := by
  have hi' : γ[T t, a.pair.torsorObject.E] ≫ i = (T t) ◁ i ≫ γ[T t, c.pair.torsorObject.E] := hi
  -- The composite of `i` with the projection of the second torsor descends along the first
  -- torsor to a map of the quotients.
  have hInv : γ[T t, a.pair.torsorObject.E] ≫ (i ≫ c.pair.torsorObject.π) =
      snd (T t) a.pair.torsorObject.E ≫ (i ≫ c.pair.torsorObject.π) := by
    calc γ[T t, a.pair.torsorObject.E] ≫ (i ≫ c.pair.torsorObject.π)
        = (γ[T t, a.pair.torsorObject.E] ≫ i) ≫ c.pair.torsorObject.π := (Category.assoc _ _ _).symm
      _ = ((T t) ◁ i ≫ γ[T t, c.pair.torsorObject.E]) ≫ c.pair.torsorObject.π := by rw [hi']
      _ = ((T t) ◁ i) ≫ (γ[T t, c.pair.torsorObject.E] ≫ c.pair.torsorObject.π) := Category.assoc _ _ _
      _ = ((T t) ◁ i) ≫ snd (T t) c.pair.torsorObject.E ≫ c.pair.torsorObject.π := by
          rw [show γ[T t, c.pair.torsorObject.E] ≫ c.pair.torsorObject.π =
            snd (T t) c.pair.torsorObject.E ≫ c.pair.torsorObject.π
            from c.pair.torsorObject.isTorsor.actOver]
      _ = (snd (T t) a.pair.torsorObject.E ≫ i) ≫ c.pair.torsorObject.π := by
          rw [← Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd]
      _ = snd (T t) a.pair.torsorObject.E ≫ (i ≫ c.pair.torsorObject.π) := Category.assoc _ _ _
  obtain ⟨j, hj, -⟩ :=
    IsFppfGTorsor.existsUnique_descend (G := T t) a.pair.torsorObject.π (i ≫ c.pair.torsorObject.π) hInv
  have hcomm : i ≫ c.pair.torsorObject.π = a.pair.torsorObject.π ≫ j := hj.symm
  -- The base-changed torsor over the first quotient.
  letI hPmod : ModObj (T t) (pullback c.pair.torsorObject.π j) :=
    pullbackModObj c.pair.torsorObject.π j c.pair.torsorObject.isTorsor.actOver
  haveI hTor := (QuotientStack.pullback_isFppfGTorsor j c.pair.torsorObject).1
  have hFst : γ[T t, pullback c.pair.torsorObject.π j] ≫ pullback.fst c.pair.torsorObject.π j =
      (T t) ◁ pullback.fst c.pair.torsorObject.π j ≫ γ[T t, c.pair.torsorObject.E] := by
    change pullbackSMul c.pair.torsorObject.π j c.pair.torsorObject.isTorsor.actOver ≫
        pullback.fst c.pair.torsorObject.π j = _
    exact pullback.lift_fst _ _ _
  have hSnd : γ[T t, pullback c.pair.torsorObject.π j] ≫ pullback.snd c.pair.torsorObject.π j =
      snd (T t) (pullback c.pair.torsorObject.π j) ≫ pullback.snd c.pair.torsorObject.π j := by
    change pullbackSMul c.pair.torsorObject.π j c.pair.torsorObject.isTorsor.actOver ≫
        pullback.snd c.pair.torsorObject.π j = _
    exact pullback.lift_snd _ _ _
  -- The comparison map from the first torsor to the pullback is `G`-equivariant.
  have hγ : γ[T t, a.pair.torsorObject.E] ≫ pullback.lift i a.pair.torsorObject.π hcomm =
      (T t) ◁ pullback.lift i a.pair.torsorObject.π hcomm ≫
        γ[T t, pullback c.pair.torsorObject.π j] := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, hi', hFst,
        ← MonoidalCategory.whiskerLeft_comp_assoc]
    · simp only [Category.assoc, pullback.lift_snd, hSnd,
        a.pair.torsorObject.isTorsor.actOver,
        CartesianMonoidalCategory.whiskerLeft_snd_assoc]
  haveI hθMod : IsModHom (T t) (pullback.lift i a.pair.torsorObject.π hcomm) := ⟨hγ⟩
  haveI hθIso : IsIso (pullback.lift i a.pair.torsorObject.π hcomm) :=
    isIso_of_torsor_hom a.pair.torsorObject.π (pullback.snd c.pair.torsorObject.π j) _
      (pullback.lift_snd i _ hcomm) (fun _ g l => IsModHom.map_smul (M := T t) _ g l)
  have hPB : IsPullback i a.pair.torsorObject.π c.pair.torsorObject.π j :=
    IsPullback.of_iso_pullback ⟨hcomm⟩ (asIso (pullback.lift i a.pair.torsorObject.π hcomm))
      (pullback.lift_fst i _ hcomm) (pullback.lift_snd i _ hcomm)
  -- Closed immersions descend along the flat surjective torsor.
  have hPBleft : IsPullback i.left a.pair.torsorObject.π.left c.pair.torsorObject.π.left j.left :=
    (Stacks.CategoryTheory.Over.isPullback_iff_left i a.pair.torsorObject.π
      c.pair.torsorObject.π j hcomm).mp hPB
  have hπc : ((@AlgebraicGeometry.Surjective ⊓ @AlgebraicGeometry.Flat ⊓
      @AlgebraicGeometry.LocallyOfFinitePresentation :
      CategoryTheory.MorphismProperty Scheme.{u})) c.pair.torsorObject.π.left :=
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have hjc : AlgebraicGeometry.IsClosedImmersion j.left :=
    Stacks.Descent.isClosedImmersion_descendsAlong_fppf.of_isPullback hPBleft hπc
      (inferInstance : AlgebraicGeometry.IsClosedImmersion i.left)
  exact ⟨j, hPB, hjc⟩

end HodgeAtoms.Stack
