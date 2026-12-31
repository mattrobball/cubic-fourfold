module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_point_etale_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.FaithfullyFlatLocalHom
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.PullbackStalk.ElementsColimit
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_map_flat_at_geometric_point
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.flat_etale_chart_at_geometric_point
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stalkIso_of_etaleChart_at_geometric_point
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.module_pullback_stalk_map_zero
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.induced_etale_point_pushforward
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.geometric_point_etale_point_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- A faithfully flat stalk map for a flat representable morphism of Deligne–Mumford stacks,
at a point represented by a geometric point. Flatness is `structureMap_stalk_flat`; locality of
the stalk map follows from the strict-henselization description of the stalk rings, and a flat
local homomorphism of local rings is faithfully flat. -/
theorem faithfullyFlat_structureMap_stalk_of_flat
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hg : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) g)
    (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X'.toSchPseudofunctor))
    (x : GeometricPoint X') (e : p.fiber ≅ geometricPointEtaleFiber x.point) :
    RingHom.FaithfullyFlat
      (((p.sheafFiber (A := CommRingCat.{u + 1})).map
        (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom) := by
  have hflat : RingHom.Flat
      (((p.sheafFiber (A := CommRingCat.{u + 1})).map
        (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom) :=
    structureMap_stalk_flat g hX hX' hg p x e
  obtain ⟨U, a, ha, V, b, hb, f, _hf, φs, hφs, _hsq, s, t, htf, _hT, _hS,
    ηT, ηS, ηsq, hcompat⟩ :=
    exists_flatEtaleChart_at_geometricPoint g hX hX' hg x
  obtain ⟨ξ, y, _hy, φr, hφr, i₁, i₂, hsq⟩ :=
    stalkIso_of_etaleChart_at_geometricPoint g hX hX' p x e
      U a ha V b hb f φs hφs ηsq s t htf ηT ηS hcompat
  haveI : IsLocalRing ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
      ((Sheaf.ringedInverseImage
        (inducedEtaleRingedToposMorphism g hX hX').geometric).obj
        (structureSheafCommRing X.toSchPseudofunctor))) :=
    i₁.symm.isLocalRing
  haveI : IsLocalRing ↥((p.sheafFiber (A := CommRingCat.{u + 1})).obj
      (structureSheafCommRing X'.toSchPseudofunctor)) :=
    i₂.symm.isLocalRing
  haveI : IsLocalHom φr := by
    refine ⟨?_⟩
    intro a ha
    rw [isUnit_iff_ne_zero] at ha ⊢
    intro ha0
    apply ha
    rw [ha0, map_zero]
  have hm_local : IsLocalHom (TauCeti.StrictHenselization.map (f.stalkMap y).hom φr hφr) :=
    TauCeti.StrictHenselization.isLocalHom_map _ _ hφr
  haveI : IsLocalHom
      (((p.sheafFiber (A := CommRingCat.{u + 1})).map
        (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom) := by
    refine ⟨?_⟩
    intro a hua
    have h2 : (TauCeti.StrictHenselization.map (f.stalkMap y).hom φr hφr) (i₁ a) =
        i₂ ((((p.sheafFiber (A := CommRingCat.{u + 1})).map
          (inducedEtaleRingedToposMorphism g hX hX').structureMap).hom) a) := by
      have h := DFunLike.congr_fun hsq a
      simpa using h
    have h1 : IsUnit (i₁ a) :=
      hm_local.map_nonunit (i₁ a) (by rw [h2]; exact hua.map i₂.toRingHom)
    have h3 : IsUnit (i₁.symm.toRingHom (i₁ a)) := h1.map i₁.symm.toRingHom
    simpa using h3
  exact Stacks.RingHom.Flat.faithfullyFlat_of_isLocalHom hflat

/-- The geometric-point étale fiber functor depends, up to natural isomorphism, only on the
object that a scheme-valued point gives at the identity of its source scheme. -/
theorem geometricPointEtaleFiber_iso_of_val_iso
    {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (x y : StackInGroupoids.Hom (schemeStack T) X)
    (e : ((x.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) ≅
      ((y.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))) :
    Nonempty (geometricPointEtaleFiber x ≅ geometricPointEtaleFiber y) := by
  classical
  have hval_ext : ∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
      {z₁ z₂ : geometricPointEtaleFiberValue y V} (hsnd : z₁.snd = z₂.snd),
      z₁.iso.hom ≫ (V.v.app ⟨op T⟩).toFunctor.map (eqToHom hsnd) = z₂.iso.hom →
      z₁ = z₂ := by
    intro V z₁ z₂ hsnd hiso
    cases z₁ with | mk a₁ b₁ e₁ =>
    cases z₂ with | mk a₂ b₂ e₂ =>
    dsimp at hsnd hiso
    cases a₁ with | mk u₁ =>
    cases a₂ with | mk u₂ =>
    cases u₁; cases u₂
    subst hsnd
    rw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id] at hiso
    congr 1
    exact Iso.ext hiso
  refine ⟨?_⟩
  rw [geometricPointEtaleFiber_eq_functor x, geometricPointEtaleFiber_eq_functor y]
  have hleft : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (w : geometricPointEtaleFiberValue y V),
      (⟨w.fst, w.snd, e.symm ≪≫ (e ≪≫ w.iso)⟩ :
        geometricPointEtaleFiberValue y V) = w := by
    intro V w
    cases w with | mk aa bb ee =>
    cases aa
    dsimp [geometricPointEtaleFiberValue] at ee ⊢
    congr 1
    apply Iso.ext
    simp
  have hright : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (w : geometricPointEtaleFiberValue x V),
      (⟨w.fst, w.snd, e ≪≫ (e.symm ≪≫ w.iso)⟩ :
        geometricPointEtaleFiberValue x V) = w := by
    intro V w
    cases w with | mk aa bb ee =>
    cases aa
    dsimp [geometricPointEtaleFiberValue] at ee ⊢
    congr 1
    apply Iso.ext
    simp
  have hnat : ∀ {V W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : V ⟶ W)
      (w : geometricPointEtaleFiberValue x V),
      (⟨(geometricPointEtaleFiberMap x f w).fst,
          (geometricPointEtaleFiberMap x f w).snd,
          e.symm ≪≫ (geometricPointEtaleFiberMap x f w).iso⟩ :
          geometricPointEtaleFiberValue y W) =
        geometricPointEtaleFiberMap y f
          (⟨w.fst, w.snd, e.symm ≪≫ w.iso⟩ : geometricPointEtaleFiberValue y V) := by
    intro V W f w
    cases w with | mk aa bb ee =>
    cases aa
    dsimp [geometricPointEtaleFiberValue] at ee ⊢
    refine hval_ext ?_ ?_
    · simp only [geometricPointEtaleFiberMap_snd]
    · simp only [geometricPointEtaleFiberMap_iso_hom, Iso.trans_hom, Iso.symm_hom,
        Category.assoc, ← CategoryTheory.Functor.map_comp, eqToHom_trans]
  refine NatIso.ofComponents (fun V => ?_) (fun {V W} f => ?_)
  · exact
      { hom := ↾fun (z : geometricPointEtaleFiberValue x V) =>
          (⟨z.fst, z.snd, e.symm ≪≫ z.iso⟩ :
            geometricPointEtaleFiberValue y V)
        inv := ↾fun (z : geometricPointEtaleFiberValue y V) =>
          (⟨z.fst, z.snd, e ≪≫ z.iso⟩ :
            geometricPointEtaleFiberValue x V)
        hom_inv_id := by
          apply ConcreteCategory.hom_ext
          intro z
          exact hright V z
        inv_hom_id := by
          apply ConcreteCategory.hom_ext
          intro z
          exact hleft V z }
  · apply ConcreteCategory.hom_ext
    intro z
    exact hnat f z

/-- Faithful flatness at the lifted geometric stalks detects vanishing for
arbitrary module sheaves, including the cohomology of a cone. -/
theorem smoothSurjectivePullbackZero_allModules {X X' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (g : StackInGroupoids.Hom X' X)
    (hSmoothSurjective : SmoothSurjectiveDMStackHom hX' hX g)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hPullbackZero : Limits.IsZero ((Sheaf.modulePullback
      (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing X'.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hX hX')).obj M)) :
    ∀ (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X.toSchPseudofunctor)),
      (∃ x : GeometricPoint X, Nonempty (p.fiber ≅ geometricPointEtaleFiber x.point)) →
        Limits.IsZero ((p.sheafFiber (A := AddCommGrpCat.{u + 1})).obj
          ((SheafOfModules.toSheaf
            (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).obj M)) := by
  intro p hp
  obtain ⟨x, ⟨e_x⟩⟩ := hp
  obtain ⟨U, pAtlas, hpAtlasEt, hpAtlasSurj, hhSmooth, hhSurj⟩ :=
    (smoothSurjectiveDMStackHom_iff hX' hX g).mp hSmoothSurjective
  let h : StackInGroupoids.Hom (schemeStack U) X := pAtlas.vcomp g
  have hU : IsDeligneMumford (schemeStack U) := schemeStack_isDeligneMumford U
  -- A smooth representable morphism is in particular flat representable.
  have hFlat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) h := by
    rcases hhSmooth with ⟨hG, hG', hsome⟩
    refine ⟨hG, hG', ?_⟩
    intro T t
    obtain ⟨R, π, hf⟩ := hsome T t
    refine ⟨R, π, ?_⟩
    haveI : AlgebraicGeometry.Smooth (yoneda.preimage (π.a ≫ R.toBase)) := hf
    exact inferInstance
  -- Lift the geometric point `x` to the smooth atlas `h : schemeStack U ⟶ X`.
  let T : Scheme.{u} := Spec (CommRingCat.of x.K)
  let x₀ : X.toSchPseudofunctor.obj ⟨op T⟩ :=
    (x.point.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))
  let atlas : SmoothAtlas X.toSchPseudofunctor :=
    { U := U
      map := h
      isSmooth := hhSmooth
      isSurjective := hhSurj }
  obtain ⟨a, ⟨e_lift⟩⟩ := atlas.lift_geometricPoint x.K x₀
  let y : GeometricPoint (schemeStack U) := ⟨x.K, schemeStackMap a⟩
  -- Evaluate the composite point `y ≫ h` at the identity of `Spec K`.
  have hy : ((y.point.vcomp h).app ⟨op T⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 T))) =
      (h.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk a)) := by
    change (h.app ⟨op T⟩).toFunctor.obj
      (((schemeStackMap a).app ⟨op T⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 T)))) = _
    have hmap := schemeStackMap_app_obj_point a (b := op T) (ψ := 𝟙 T)
    have hmap' := congrArg (h.app ⟨op T⟩).toFunctor.obj hmap
    simp only [Category.id_comp] at hmap'
    exact hmap'
  -- Match `p` with a point of the small étale site of `U`.
  obtain ⟨pU, ⟨eU⟩⟩ :=
    exists_point_geometricPointEtaleFiber hU (schemeStackMap a)
  obtain ⟨q, ⟨hqSheaf⟩, ⟨hqFiber⟩⟩ :=
    exists_point_sheafFiber_inducedEtale h hX hU pU
  obtain ⟨isoSec⟩ :=
    sectionPairFunctor_sheafFiber_of_flat h hX hU hFlat pU y eU
  have e_val : ((x.point.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) ≅
      (((y.point.vcomp h).app ⟨op T⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 T)))) :=
    e_lift.symm ≪≫ eqToIso hy.symm
  obtain ⟨e_xy⟩ := geometricPointEtaleFiber_iso_of_val_iso x.point (y.point.vcomp h) e_val
  have e_pq : p.fiber ≅ q.fiber := e_x ≪≫ e_xy ≪≫ isoSec.symm ≪≫ hqFiber.symm
  have e_match : p.sheafFiber (A := Type (u + 1)) ≅
      (inducedEtaleRingedToposMorphism h hX hU).geometric.L ⋙
        pU.sheafFiber (A := Type (u + 1)) :=
    Stacks.CategoryTheory.GrothendieckTopology.Point.sheafFiberIsoOfFiberIso p q e_pq ≪≫ hqSheaf
  -- The structure-map stalk at `pU` is faithfully flat.
  have hff : RingHom.FaithfullyFlat
      (((pU.sheafFiber (A := CommRingCat.{u + 1})).map
        (inducedEtaleRingedToposMorphism h hX hU).structureMap).hom) :=
    faithfullyFlat_structureMap_stalk_of_flat h hX hU hFlat pU y eU
  -- The pullback along the atlas `h` of `M` is zero.
  let φg := inducedEtaleRingedToposMorphism g hX hX'
  let φp := inducedEtaleRingedToposMorphism pAtlas hX' hU
  let φh := inducedEtaleRingedToposMorphism h hX hU
  let compIso :=
    Sheaf.modulePullbackTwoIso.{u + 1}
      (etaleRingedToposCompositionIso g pAtlas hX hX' hU) ≪≫
      Sheaf.modulePullbackCompIso.{u + 1} φg φp
  have hPullbackHZero : Limits.IsZero
      ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack U).toSchPseudofunctor) φh).obj M) := by
    letI : (Sheaf.modulePullback.{u + 1}
        (structureSheafCommRing X'.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack U).toSchPseudofunctor) φp).IsLeftAdjoint :=
      (Sheaf.modulePullbackDirectImageAdjunction.{u + 1} _ _ φp).isLeftAdjoint
    have hObjZero : Limits.IsZero
        ((Sheaf.modulePullback.{u + 1}
          (structureSheafCommRing X'.toSchPseudofunctor)
          (structureSheafCommRing (schemeStack U).toSchPseudofunctor) φp).obj
          ((Sheaf.modulePullback.{u + 1}
            (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing X'.toSchPseudofunctor) φg).obj M)) :=
      Functor.map_isZero (Sheaf.modulePullback.{u + 1}
        (structureSheafCommRing X'.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack U).toSchPseudofunctor) φp) hPullbackZero
    exact Limits.IsZero.of_iso hObjZero (compIso.app M)
  -- The stalk map at `pU` of the pullback along `h` of `id_M` is therefore zero.
  have hMapZero : ((pU.sheafFiber (A := AddCommGrpCat.{u + 1})).map
      ((SheafOfModules.toSheaf
        (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor))).map
        ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing (schemeStack U).toSchPseudofunctor) φh).map (𝟙 M)))) = 0 := by
    have hid : (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack U).toSchPseudofunctor) φh).map (𝟙 M) = 0 := by
      have h := (Limits.IsZero.iff_id_eq_zero _).mp hPullbackHZero
      simpa using h
    rw [hid]
    simp
  have hstalkzero :=
    modulePullback_stalkMap_eq_zero_of_faithfullyFlat h hX hU M M (𝟙 M)
      p pU e_match hff hMapZero
  have hinner : (SheafOfModules.toSheaf
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).map (𝟙 M) =
      𝟙 ((SheafOfModules.toSheaf
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).obj M) :=
    (SheafOfModules.toSheaf
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).map_id M
  have houter : (p.sheafFiber (A := AddCommGrpCat.{u + 1})).map
      (𝟙 ((SheafOfModules.toSheaf
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).obj M)) =
      𝟙 ((p.sheafFiber (A := AddCommGrpCat.{u + 1})).obj
        ((SheafOfModules.toSheaf
          (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).obj M)) :=
    (p.sheafFiber (A := AddCommGrpCat.{u + 1})).map_id _
  rw [hinner, houter] at hstalkzero
  exact (Limits.IsZero.iff_id_eq_zero _).mpr hstalkzero

/-- A zero pullback along a smooth surjective morphism of Deligne–Mumford stacks has zero fiber
at every geometric point of the target. -/
@[blueprint "smooth_surjective_pullback_zero_geometric_stalks"]
theorem smoothSurjectivePullbackZero_geometricStalks {X X' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (g : StackInGroupoids.Hom X' X)
    (hSmoothSurjective : SmoothSurjectiveDMStackHom hX' hX g)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hM : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) M)
    (hPullbackZero : Limits.IsZero ((Sheaf.modulePullback
      (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing X'.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hX hX')).obj M)) :
    ∀ (p : GrothendieckTopology.Point.{u + 1} (etaleTopology X.toSchPseudofunctor)),
      (∃ x : GeometricPoint X, Nonempty (p.fiber ≅ geometricPointEtaleFiber x.point)) →
        Limits.IsZero ((p.sheafFiber (A := AddCommGrpCat.{u + 1})).obj
          ((SheafOfModules.toSheaf
            (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).obj M)) := by
  exact smoothSurjectivePullbackZero_allModules hX hX' g hSmoothSurjective M hPullbackZero

end HodgeAtoms.Stack
