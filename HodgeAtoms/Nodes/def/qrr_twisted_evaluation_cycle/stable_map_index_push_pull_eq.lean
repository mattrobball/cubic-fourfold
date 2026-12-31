module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_push_pull
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_nonempty
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_push_pull.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.stable_map_obstruction_amplitude_of_universal_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackIdIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_identity_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ}
  {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}

section Generic

variable {A B C : StackInGroupoids.{0}}

/-- For `f : B → C`, `g : A → B` and a 2-isomorphism `g ≫ f ≅ k`, module pullback along the
induced morphisms satisfies the corresponding composability comparison: pullback along `f`
then pullback along `g` is isomorphic to pullback along `k`. -/
private noncomputable def triangle
    (hA : IsDeligneMumford A) (hB : IsDeligneMumford B) (hC : IsDeligneMumford C)
    (g : StackInGroupoids.Hom A B) (f : StackInGroupoids.Hom B C)
    (k : StackInGroupoids.Hom A C)
    (α : (show A.toSchPseudofunctor ⟶ C.toSchPseudofunctor from g.vcomp f) ≅
      (show A.toSchPseudofunctor ⟶ C.toSchPseudofunctor from k)) :
    let Fg : ModEt[B] ⥤ ModEt[A] :=
      Sheaf.modulePullback (RingEt[B]) (RingEt[A]) (inducedEtaleRingedToposMorphism g hB hA)
    let Ff : ModEt[C] ⥤ ModEt[B] :=
      Sheaf.modulePullback (RingEt[C]) (RingEt[B]) (inducedEtaleRingedToposMorphism f hC hB)
    let Fk : ModEt[C] ⥤ ModEt[A] :=
      Sheaf.modulePullback (RingEt[C]) (RingEt[A]) (inducedEtaleRingedToposMorphism k hC hA)
    Ff ⋙ Fg ≅ Fk := by
  let := Pseudofunctor.StrongTrans.homCategory (F := A.toSchPseudofunctor) (G := C.toSchPseudofunctor)
  let Fg : ModEt[B] ⥤ ModEt[A] :=
    Sheaf.modulePullback (RingEt[B]) (RingEt[A]) (inducedEtaleRingedToposMorphism g hB hA)
  let Ff : ModEt[C] ⥤ ModEt[B] :=
    Sheaf.modulePullback (RingEt[C]) (RingEt[B]) (inducedEtaleRingedToposMorphism f hC hB)
  let Fk : ModEt[C] ⥤ ModEt[A] :=
    Sheaf.modulePullback (RingEt[C]) (RingEt[A]) (inducedEtaleRingedToposMorphism k hC hA)
  let c : Sheaf.RingedToposMorphism.Iso
      (inducedEtaleRingedToposMorphism (g.vcomp f) hC hA)
      (inducedEtaleRingedToposMorphism k hC hA) :=
    etaleRingedToposTwoCellIso hC hA α
  have h1 : Sheaf.modulePullback (RingEt[C]) (RingEt[A])
        (inducedEtaleRingedToposMorphism (g.vcomp f) hC hA) ≅
      Sheaf.modulePullback (RingEt[C]) (RingEt[A])
        ((inducedEtaleRingedToposMorphism f hC hB).comp
          (inducedEtaleRingedToposMorphism g hB hA)) :=
    Sheaf.modulePullbackTwoIso.{1}
      (etaleRingedToposCompositionIso f g hC hB hA)
  have h2 : Sheaf.modulePullback (RingEt[C]) (RingEt[A])
        ((inducedEtaleRingedToposMorphism f hC hB).comp
          (inducedEtaleRingedToposMorphism g hB hA)) ≅ Ff ⋙ Fg :=
    Sheaf.modulePullbackCompIso.{1}
      (inducedEtaleRingedToposMorphism f hC hB)
      (inducedEtaleRingedToposMorphism g hB hA)
  have h3 : Sheaf.modulePullback (RingEt[C]) (RingEt[A])
        (inducedEtaleRingedToposMorphism (g.vcomp f) hC hA) ≅
      Sheaf.modulePullback (RingEt[C]) (RingEt[A])
        (inducedEtaleRingedToposMorphism k hC hA) :=
    Sheaf.modulePullbackTwoIso.{1} c
  exact (h1 ≪≫ h2).symm.trans h3

/-- Module pullback along the induced morphism of the identity is the identity functor. -/
private noncomputable def pid (W : StackInGroupoids.{0}) (hW : IsDeligneMumford W) :
    let F : ModEt[W] ⥤ ModEt[W] :=
      Sheaf.modulePullback (RingEt[W]) (RingEt[W])
        (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id W.toSchPseudofunctor) hW hW)
    F ≅ 𝟭 (ModEt[W]) :=
  Sheaf.modulePullbackTwoIso.{1} (etaleRingedToposIdentityIso W hW) ≪≫
    Sheaf.modulePullbackIdIso (RingEt[W])

end Generic

/-- The index module `π_* f^* E` is the same for every universal curve of `M = M_{0,n}(Y, β)`:
universal curves are unique up to equivalence compatible with the maps to `M` and `Y`. -/
@[blueprint "stable_map_index_push_pull_eq"]
theorem stableMapIndexPushPull_eq (U : StableMapUniversalCurve Y n β)
    (E : ModEt[schemeStack Y.scheme]) :
    Nonempty (U.pushPull (stableMapDMRealization_dm Y n β).1 E ≅
      (stableMapUniversalCurve_nonempty Y n β).some.pushPull
        (stableMapDMRealization_dm Y n β).1 E) := by
  let hM : IsDeligneMumford (stableMapDMRealization Y n β).X := (stableMapDMRealization_dm Y n β).1
  let hY : IsDeligneMumford (schemeStack Y.scheme) := schemeStack_isDeligneMumford Y.scheme
  let V : StableMapUniversalCurve Y n β := (stableMapUniversalCurve_nonempty Y n β).some
  change Nonempty (U.pushPull hM E ≅ V.pushPull hM E)
  obtain ⟨Φ, hΦ, ⟨a⟩, ⟨b⟩⟩ :=
    universalLiftFiberwiseEquivBoth Y n β U.p U.q U.h U.f U.isLift V.p V.q V.h V.f V.isLift
  let _ : ∀ t, (Φ.app t).toFunctor.IsEquivalence := fun t =>
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff Φ).mp hΦ t.as.unop
  let J := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence Φ
  let PΦ : ModEt[V.curve] ⥤ ModEt[U.curve] :=
    Sheaf.modulePullback (RingEt[V.curve]) (RingEt[U.curve])
      (inducedEtaleRingedToposMorphism Φ V.isDeligneMumford U.isDeligneMumford)
  let PJ : ModEt[U.curve] ⥤ ModEt[V.curve] :=
    Sheaf.modulePullback (RingEt[U.curve]) (RingEt[V.curve])
      (inducedEtaleRingedToposMorphism J.inv U.isDeligneMumford V.isDeligneMumford)
  let K : ModEt[V.curve] ≌ ModEt[U.curve] :=
    CategoryTheory.Equivalence.mk PΦ PJ
      ((triangle V.isDeligneMumford U.isDeligneMumford V.isDeligneMumford J.inv Φ
        (Pseudofunctor.StrongTrans.id V.curve.toSchPseudofunctor) J.counit) ≪≫
        pid V.curve V.isDeligneMumford).symm
      ((triangle U.isDeligneMumford V.isDeligneMumford U.isDeligneMumford Φ J.inv
        (Pseudofunctor.StrongTrans.id U.curve.toSchPseudofunctor) J.unit.symm) ≪≫
        pid U.curve U.isDeligneMumford)
  let Dπ : (W : StableMapUniversalCurve Y n β) →
      ModEt[W.curve] ⥤ ModEt[(stableMapDMRealization Y n β).X] := fun W =>
    Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism W.proj hM W.isDeligneMumford)
  let Pπ : (W : StableMapUniversalCurve Y n β) →
      ModEt[(stableMapDMRealization Y n β).X] ⥤ ModEt[W.curve] := fun W =>
    Sheaf.modulePullback (RingEt[(stableMapDMRealization Y n β).X]) (RingEt[W.curve])
      (inducedEtaleRingedToposMorphism W.proj hM W.isDeligneMumford)
  let Pf : (W : StableMapUniversalCurve Y n β) →
      ModEt[schemeStack Y.scheme] ⥤ ModEt[W.curve] := fun W =>
    Sheaf.modulePullback (RingEt[schemeStack Y.scheme]) (RingEt[W.curve])
      (inducedEtaleRingedToposMorphism W.f hY W.isDeligneMumford)
  have s : Pπ V ⋙ K.functor ≅ Pπ U :=
    triangle U.isDeligneMumford V.isDeligneMumford hM Φ V.proj U.proj a
  have t : Pf V ⋙ K.functor ≅ Pf U :=
    triangle U.isDeligneMumford V.isDeligneMumford hY Φ V.f U.f b
  let Aπ : (W : StableMapUniversalCurve Y n β) → Pπ W ⊣ Dπ W := fun W =>
    Sheaf.modulePullbackDirectImageAdjunction (RingEt[(stableMapDMRealization Y n β).X])
      (RingEt[W.curve]) (inducedEtaleRingedToposMorphism W.proj hM W.isDeligneMumford)
  have r : Dπ U ≅ K.inverse ⋙ Dπ V :=
    Adjunction.rightAdjointUniq (Aπ U)
      (Adjunction.ofNatIsoLeft (Adjunction.comp (Aπ V) K.toAdjunction) s)
  rw [StableMapUniversalCurve.pushPull_def, StableMapUniversalCurve.pushPull_def]
  exact ⟨(Dπ U).mapIso (t.app E).symm ≪≫ r.app (K.functor.obj ((Pf V).obj E)) ≪≫
    (Dπ V).mapIso (K.unitIso.app ((Pf V).obj E)).symm⟩

end HodgeAtoms.Stack
