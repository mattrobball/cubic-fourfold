module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.AlgebraicGeometry.Fiber
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.RelativeProj.Basic
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import HodgeAtoms.Nodes.def.stack_layer.stable_map_slice_pseudofunctor
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.acyclic_pushforward_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.base_change_iso_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.section_algebra_base_change.tensor_pow_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.section_algebra_base_change.monoidal_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.section_algebra_base_change.api
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Monoidal

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory

namespace HodgeAtoms.HilbertGraph

/-- Base change of a section algebra along a Cartesian square: for a proper, flat,
locally finitely presented morphism π : C₁ ⟶ S₁, a Cartesian square with π' : C₂ ⟶ S₂,
g : S₂ ⟶ S₁ and k : C₂ ⟶ C₁, invertible sheaves L on C₁ and L' on C₂ with an isomorphism
from the pullback of L along k to L', a graded quasicoherent algebra A over S₁ satisfying
the section-algebra predicate for (π, L), and vanishing of the positive fibre cohomology of
every tensor power of L, the pullback of A along g satisfies the section-algebra predicate
for (π', L'). -/
@[blueprint "section_algebra_base_change"]
theorem sectionAlgebraBaseChange {C₁ S₁ C₂ S₂ : Scheme.{0}} {π : C₁ ⟶ S₁} {π' : C₂ ⟶ S₂}
    {g : S₂ ⟶ S₁} {k : C₂ ⟶ C₁} (sq : IsPullback k π' π g) [IsProper π] [Flat π]
    [LocallyOfFinitePresentation π] (L : InvertibleSheaf C₁) (L' : InvertibleSheaf C₂)
    (eL : (InvertibleSheaf.pullback k).obj L ≅ L') (A : GradedQuasicoherentAlgebra S₁)
    (hA : ∃ e : ∀ m, A.obj.X m ≅
        (Scheme.Modules.pushforward π).obj (TauCeti.tensorPow L.obj m),
      A.obj.toMon.one ≫ (e 0).hom =
        Functor.LaxMonoidal.ε (Scheme.Modules.pushforward π) ∧
      ∀ i j, A.obj.toMon.mul i j ≫ (e (i + j)).hom =
        ((e i).hom ⊗ₘ (e j).hom) ≫
          Functor.LaxMonoidal.μ (Scheme.Modules.pushforward π) _ _ ≫
          (Scheme.Modules.pushforward π).map ((TauCeti.tensorPowAddIso L.obj i j).hom ≫
            eqToHom (congrArg (TauCeti.tensorPow L.obj) (Nat.add_comm j i))))
    (hvan : ∀ (m : ℕ) (s : S₁) (i : ℕ), 1 ≤ i →
      Subsingleton (Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback (π.fiberι s)).obj (TauCeti.tensorPow L.obj m)) i)) :
    ∃ e : ∀ m, ((GradedQuasicoherentAlgebra.pullback g).obj A).obj.X m ≅
        (Scheme.Modules.pushforward π').obj (TauCeti.tensorPow L'.obj m),
      ((GradedQuasicoherentAlgebra.pullback g).obj A).obj.toMon.one ≫ (e 0).hom =
        Functor.LaxMonoidal.ε (Scheme.Modules.pushforward π') ∧
      ∀ i j, ((GradedQuasicoherentAlgebra.pullback g).obj A).obj.toMon.mul i j ≫
          (e (i + j)).hom =
        ((e i).hom ⊗ₘ (e j).hom) ≫
          Functor.LaxMonoidal.μ (Scheme.Modules.pushforward π') _ _ ≫
          (Scheme.Modules.pushforward π').map ((TauCeti.tensorPowAddIso L'.obj i j).hom ≫
            eqToHom (congrArg (TauCeti.tensorPow L'.obj) (Nat.add_comm j i))) := by
  obtain ⟨eA, hAone, hAmul⟩ := hA
  have hFLF : ∀ m, Scheme.Modules.isFiniteLocallyFree C₁ (TauCeti.tensorPow L.obj m) := by
    intro m
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C₁ L.obj := L.property
    letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C₁
        (TauCeti.tensorPow L.obj m) :=
      TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_tensorPow (X := C₁) L.obj m
    exact ⟨inferInstance, inferInstance⟩
  have hBC : ∀ m, IsIso ((Scheme.Modules.pushforwardBaseChange sq.toCommSq).app
      (TauCeti.tensorPow L.obj m)) := by
    intro m
    have h0 := (acyclicPushforwardBaseChange π (TauCeti.tensorPow L.obj m) (hFLF m)
      (hvan m)).2.2 g
    dsimp only at h0
    exact isIso_pushforwardBaseChange_app_of_isIso_source
      (⟨(pullback.condition (f := g) (g := π)).symm⟩ :
        CommSq (pullback.snd g π) (pullback.fst g π) π g)
      sq.flip.isoPullback.hom sq.flip.isoPullback_hom_fst sq.flip.isoPullback_hom_snd
      sq.toCommSq (TauCeti.tensorPow L.obj m) h0.1
  haveI : ∀ m, IsIso ((Scheme.Modules.pushforwardBaseChange sq.toCommSq).app
      (TauCeti.tensorPow L.obj m)) := hBC
  let eL' : (Scheme.Modules.pullback k).obj L.obj ≅ L'.obj :=
    (ObjectProperty.ι _).mapIso eL
  let κ : ∀ m, (Scheme.Modules.pullback k).obj (TauCeti.tensorPow L.obj m) ≅
      TauCeti.tensorPow L'.obj m := fun m =>
    (Scheme.Modules.pullback k).mapTensorPowIso L.obj m ≪≫
      TauCeti.tensorPowMapIso eL' m
  have hκhom : ∀ m, (κ m).hom =
      ((Scheme.Modules.pullback k).mapTensorPowIso L.obj m).hom ≫
        TauCeti.tensorPowMap eL'.hom m := by
    intro m
    dsimp only [κ]
    rw [Iso.trans_hom, TauCeti.tensorPowMapIso_hom]
  have hκ0 : Functor.LaxMonoidal.ε (Scheme.Modules.pullback k) ≫ (κ 0).hom = 𝟙 _ := by
    rw [hκhom]
    simp only [Functor.mapTensorPowIso_zero, Iso.symm_hom, TauCeti.tensorPowMap_zero,
      Category.comp_id]
    rw [← Functor.Monoidal.εIso_hom, Iso.hom_inv_id]
  have htmp : ∀ {M M' : C₂.Modules} (e : M ⟶ M') {a b : ℕ} (h : a = b),
      TauCeti.tensorPowMap e a ≫ eqToHom (congrArg (TauCeti.tensorPow M') h) =
        eqToHom (congrArg (TauCeti.tensorPow M) h) ≫ TauCeti.tensorPowMap e b := by
    intro M M' e a b h
    subst h
    simp
  have hκmul : ∀ i j, Functor.LaxMonoidal.μ (Scheme.Modules.pullback k)
        (TauCeti.tensorPow L.obj i) (TauCeti.tensorPow L.obj j) ≫
        (Scheme.Modules.pullback k).map ((TauCeti.tensorPowAddIso L.obj i j).hom ≫
          eqToHom (congrArg (TauCeti.tensorPow L.obj) (Nat.add_comm j i))) ≫ (κ (i + j)).hom =
      ((κ i).hom ⊗ₘ (κ j).hom) ≫
        ((TauCeti.tensorPowAddIso L'.obj i j).hom ≫
          eqToHom (congrArg (TauCeti.tensorPow L'.obj) (Nat.add_comm j i))) := by
    intro i j
    calc Functor.LaxMonoidal.μ (Scheme.Modules.pullback k)
          (TauCeti.tensorPow L.obj i) (TauCeti.tensorPow L.obj j) ≫
          (Scheme.Modules.pullback k).map ((TauCeti.tensorPowAddIso L.obj i j).hom ≫
            eqToHom (congrArg (TauCeti.tensorPow L.obj) (Nat.add_comm j i))) ≫ (κ (i + j)).hom
        = Functor.LaxMonoidal.μ (Scheme.Modules.pullback k)
            (TauCeti.tensorPow L.obj i) (TauCeti.tensorPow L.obj j) ≫
            (Scheme.Modules.pullback k).map (TauCeti.tensorPowAddIso L.obj i j).hom ≫
              (Scheme.Modules.pullback k).map
                (eqToHom (congrArg (TauCeti.tensorPow L.obj) (Nat.add_comm j i))) ≫
                (((Scheme.Modules.pullback k).mapTensorPowIso L.obj (i + j)).hom ≫
                  TauCeti.tensorPowMap eL'.hom (i + j)) := by
          rw [hκhom (i + j)]
          simp only [Category.assoc, Functor.map_comp]
      _ = Functor.LaxMonoidal.μ (Scheme.Modules.pullback k)
            (TauCeti.tensorPow L.obj i) (TauCeti.tensorPow L.obj j) ≫
            (Scheme.Modules.pullback k).map (TauCeti.tensorPowAddIso L.obj i j).hom ≫
              ((Scheme.Modules.pullback k).mapTensorPowIso L.obj (j + i)).hom ≫
                eqToHom (congrArg
                  (TauCeti.tensorPow ((Scheme.Modules.pullback k).obj L.obj))
                  (Nat.add_comm j i)) ≫ TauCeti.tensorPowMap eL'.hom (i + j) := by
          rw [← Category.assoc
            ((Scheme.Modules.pullback k).map
              (eqToHom (congrArg (TauCeti.tensorPow L.obj) (Nat.add_comm j i))))
            (((Scheme.Modules.pullback k).mapTensorPowIso L.obj (i + j)).hom)
            (TauCeti.tensorPowMap eL'.hom (i + j)),
            mapTensorPowIso_comp_eqToHom (Scheme.Modules.pullback k) (Nat.add_comm j i)]
          simp only [Category.assoc]
      _ = (((Scheme.Modules.pullback k).mapTensorPowIso L.obj i).hom ⊗ₘ
            ((Scheme.Modules.pullback k).mapTensorPowIso L.obj j).hom) ≫
            (TauCeti.tensorPowAddIso ((Scheme.Modules.pullback k).obj L.obj) i j).hom ≫
              eqToHom (congrArg
                (TauCeti.tensorPow ((Scheme.Modules.pullback k).obj L.obj))
                (Nat.add_comm j i)) ≫ TauCeti.tensorPowMap eL'.hom (i + j) := by
          simp only [Category.assoc,
            reassoc_of% (mapTensorPowIso_comp_tensorPowAddIso_hom
              (Scheme.Modules.pullback k) L.obj i j)]
      _ = (((Scheme.Modules.pullback k).mapTensorPowIso L.obj i).hom ⊗ₘ
            ((Scheme.Modules.pullback k).mapTensorPowIso L.obj j).hom) ≫
            (TauCeti.tensorPowAddIso ((Scheme.Modules.pullback k).obj L.obj) i j).hom ≫
              TauCeti.tensorPowMap eL'.hom (j + i) ≫
                eqToHom (congrArg (TauCeti.tensorPow L'.obj) (Nat.add_comm j i)) := by
          have htmp' : TauCeti.tensorPowMap eL'.hom (j + i) ≫
              eqToHom (congrArg (TauCeti.tensorPow L'.obj) (Nat.add_comm j i)) =
              eqToHom (congrArg (TauCeti.tensorPow ((Scheme.Modules.pullback k).obj L.obj))
                (Nat.add_comm j i)) ≫ TauCeti.tensorPowMap eL'.hom (i + j) :=
            htmp eL'.hom (Nat.add_comm j i)
          rw [← htmp']
      _ = ((κ i).hom ⊗ₘ (κ j).hom) ≫
            ((TauCeti.tensorPowAddIso L'.obj i j).hom ≫
              eqToHom (congrArg (TauCeti.tensorPow L'.obj) (Nat.add_comm j i))) := by
          have hnat := (TauCeti.tensorPowAddIso_hom_naturality eL'.hom i j).symm
          rw [← Category.assoc
            (TauCeti.tensorPowAddIso ((Scheme.Modules.pullback k).obj L.obj) i j).hom
            (TauCeti.tensorPowMap eL'.hom (j + i))
            (eqToHom (congrArg (TauCeti.tensorPow L'.obj) (Nat.add_comm j i))), hnat,
            hκhom i, hκhom j]
          simp only [Category.assoc, ← MonoidalCategory.tensorHom_comp_tensorHom]
  have hmono : NatTrans.IsMonoidal (Scheme.Modules.pushforwardBaseChange sq.toCommSq) := by
    haveI : NatTrans.IsMonoidal (Scheme.Modules.pushforwardComp k π).hom :=
      Scheme.Modules.isMonoidal_pushforwardComp_hom k π
    haveI : NatTrans.IsMonoidal (Scheme.Modules.pushforwardComp π' g).hom :=
      Scheme.Modules.isMonoidal_pushforwardComp_hom π' g
    rw [Scheme.Modules.pushforwardBaseChange_eq_mate]
    exact mate_isMonoidal _ _ _
  have hcancel : ∀ m, eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X g A m).symm ≫
      eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X g A m) = 𝟙 _ := by
    intro m
    simp [eqToHom_trans]
  have hcancelE : ∀ (m : ℕ) {Z : S₂.Modules}
      (w : (Scheme.Modules.pullback g).obj (A.obj.X m) ⟶ Z),
      eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X g A m).symm ≫
        eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X g A m) ≫ w = w := by
    intro m Z w
    rw [← Category.assoc, hcancel m, Category.id_comp]
  let e' : ∀ m, ((GradedQuasicoherentAlgebra.pullback g).obj A).obj.X m ≅
      (Scheme.Modules.pushforward π').obj (TauCeti.tensorPow L'.obj m) := fun m =>
    eqToIso (GradedQuasicoherentAlgebra.pullback_obj_obj_X g A m) ≪≫
      (Scheme.Modules.pullback g).mapIso (eA m) ≪≫
      asIso ((Scheme.Modules.pushforwardBaseChange sq.toCommSq).app
        (TauCeti.tensorPow L.obj m)) ≪≫
      (Scheme.Modules.pushforward π').mapIso (κ m)
  have he'hom : ∀ m, (e' m).hom =
      eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X g A m) ≫
        ((Scheme.Modules.pullback g).map (eA m).hom ≫
          (Scheme.Modules.pushforwardBaseChange sq.toCommSq).app
            (TauCeti.tensorPow L.obj m) ≫
          (Scheme.Modules.pushforward π').map (κ m).hom) :=
    fun m => rfl
  refine ⟨e', ?_, ?_⟩
  · rw [GradedQuasicoherentAlgebra.pullback_obj_one, he'hom 0]
    calc ((Scheme.Modules.pullbackObjUnitIso g).inv ≫
          (Scheme.Modules.pullback g).map A.obj.toMon.one ≫
            eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X g A 0).symm) ≫
          (eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X g A 0) ≫
            ((Scheme.Modules.pullback g).map (eA 0).hom ≫
              (Scheme.Modules.pushforwardBaseChange sq.toCommSq).app
                (TauCeti.tensorPow L.obj 0) ≫
              (Scheme.Modules.pushforward π').map (κ 0).hom))
        = (Scheme.Modules.pullbackObjUnitIso g).inv ≫
            (Scheme.Modules.pullback g).map A.obj.toMon.one ≫
              ((Scheme.Modules.pullback g).map (eA 0).hom ≫
                (Scheme.Modules.pushforwardBaseChange sq.toCommSq).app
                  (TauCeti.tensorPow L.obj 0) ≫
                (Scheme.Modules.pushforward π').map (κ 0).hom) := by
          rw [Category.assoc, Category.assoc]
          exact congrArg (fun w => (Scheme.Modules.pullbackObjUnitIso g).inv ≫
            (Scheme.Modules.pullback g).map A.obj.toMon.one ≫ w) (hcancelE 0 _)
      _ = Functor.LaxMonoidal.ε (Scheme.Modules.pullback g) ≫
            (Scheme.Modules.pullback g).map A.obj.toMon.one ≫
              ((Scheme.Modules.pullback g).map (eA 0).hom ≫
                (Scheme.Modules.pushforwardBaseChange sq.toCommSq).app
                  (TauCeti.tensorPow L.obj 0) ≫
                (Scheme.Modules.pushforward π').map (κ 0).hom) := by
          rw [← Scheme.Modules.pullback_ε]
      _ = Functor.LaxMonoidal.ε (Scheme.Modules.pushforward π') :=
          monoidalNatTransUnitTransport hAone hκ0
  · intro i j
    rw [GradedQuasicoherentAlgebra.pullback_obj_mul, he'hom i, he'hom j, he'hom (i + j)]
    calc ((eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X g A i) ⊗ₘ
            eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X g A j)) ≫
          inv (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (A.obj.X i) (A.obj.X j)) ≫
            (Scheme.Modules.pullback g).map (A.obj.toMon.mul i j) ≫
              eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X g A (i + j)).symm) ≫
          (eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X g A (i + j)) ≫
            ((Scheme.Modules.pullback g).map (eA (i + j)).hom ≫
              (Scheme.Modules.pushforwardBaseChange sq.toCommSq).app
                (TauCeti.tensorPow L.obj (i + j)) ≫
              (Scheme.Modules.pushforward π').map (κ (i + j)).hom))
        = (eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X g A i) ⊗ₘ
            eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X g A j)) ≫
          inv (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (A.obj.X i) (A.obj.X j)) ≫
            (Scheme.Modules.pullback g).map (A.obj.toMon.mul i j) ≫
              ((Scheme.Modules.pullback g).map (eA (i + j)).hom ≫
                (Scheme.Modules.pushforwardBaseChange sq.toCommSq).app
                  (TauCeti.tensorPow L.obj (i + j)) ≫
                (Scheme.Modules.pushforward π').map (κ (i + j)).hom) := by
          rw [Category.assoc, Category.assoc, Category.assoc]
          exact congrArg (fun w => (eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X g A i) ⊗ₘ
              eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X g A j)) ≫
            inv (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) (A.obj.X i) (A.obj.X j)) ≫
              (Scheme.Modules.pullback g).map (A.obj.toMon.mul i j) ≫ w) (hcancelE (i + j) _)
      _ = (eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X g A i) ⊗ₘ
            eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X g A j)) ≫
          Functor.LaxMonoidal.μ (Scheme.Modules.pullback g) (A.obj.X i) (A.obj.X j) ≫
            (Scheme.Modules.pullback g).map (A.obj.toMon.mul i j) ≫
              ((Scheme.Modules.pullback g).map (eA (i + j)).hom ≫
                (Scheme.Modules.pushforwardBaseChange sq.toCommSq).app
                  (TauCeti.tensorPow L.obj (i + j)) ≫
                (Scheme.Modules.pushforward π').map (κ (i + j)).hom) := by
          rw [Functor.Monoidal.inv_δ]
      _ = (eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X g A i) ⊗ₘ
            eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X g A j)) ≫
          (((Scheme.Modules.pullback g).map (eA i).hom ≫
              (Scheme.Modules.pushforwardBaseChange sq.toCommSq).app
                (TauCeti.tensorPow L.obj i) ≫
              (Scheme.Modules.pushforward π').map (κ i).hom) ⊗ₘ
            ((Scheme.Modules.pullback g).map (eA j).hom ≫
              (Scheme.Modules.pushforwardBaseChange sq.toCommSq).app
                (TauCeti.tensorPow L.obj j) ≫
              (Scheme.Modules.pushforward π').map (κ j).hom)) ≫
            Functor.LaxMonoidal.μ (Scheme.Modules.pushforward π')
              (TauCeti.tensorPow L'.obj i) (TauCeti.tensorPow L'.obj j) ≫
              (Scheme.Modules.pushforward π').map
                ((TauCeti.tensorPowAddIso L'.obj i j).hom ≫
                  eqToHom (congrArg (TauCeti.tensorPow L'.obj) (Nat.add_comm j i))) := by
          exact congrArg (CategoryStruct.comp
            (eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X g A i) ⊗ₘ
              eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X g A j)))
            (monoidalNatTransTensorTransport (hAmul i j) (hκmul i j))
      _ = ((eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X g A i) ≫
              ((Scheme.Modules.pullback g).map (eA i).hom ≫
                (Scheme.Modules.pushforwardBaseChange sq.toCommSq).app
                  (TauCeti.tensorPow L.obj i) ≫
                (Scheme.Modules.pushforward π').map (κ i).hom)) ⊗ₘ
            (eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X g A j) ≫
              ((Scheme.Modules.pullback g).map (eA j).hom ≫
                (Scheme.Modules.pushforwardBaseChange sq.toCommSq).app
                  (TauCeti.tensorPow L.obj j) ≫
                (Scheme.Modules.pushforward π').map (κ j).hom))) ≫
            Functor.LaxMonoidal.μ (Scheme.Modules.pushforward π')
              (TauCeti.tensorPow L'.obj i) (TauCeti.tensorPow L'.obj j) ≫
              (Scheme.Modules.pushforward π').map
                ((TauCeti.tensorPowAddIso L'.obj i j).hom ≫
                  eqToHom (congrArg (TauCeti.tensorPow L'.obj) (Nat.add_comm j i))) := by
          simp only [Category.assoc, ← MonoidalCategory.tensorHom_comp_tensorHom]

end HodgeAtoms.HilbertGraph
