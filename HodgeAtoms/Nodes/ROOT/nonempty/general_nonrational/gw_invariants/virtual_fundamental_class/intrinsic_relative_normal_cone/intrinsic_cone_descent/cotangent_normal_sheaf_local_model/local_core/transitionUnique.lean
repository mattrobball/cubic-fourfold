module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientTransitionModel
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.extendChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.torsorTranslatedSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarMap
import Mathlib.AlgebraicGeometry.EffectiveEpi
import HodgeAtoms.Nodes.Concepts.bf_cone_points_surjective_over_base.total_category_lifts
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.strongTransIsoOfCoGrothendieckMapIsoPublic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack.CotangentLocal

variable {U V : Scheme.{0}} {A' C' : Over V} {A C : Over U}
  [GrpObj A'] [ModObj A' C'] [GrpObj A] [ModObj A C]
  {D : Type*} [Category* D] {h : V ⟶ U} {a : A'.left ⟶ A.left} {c : C'.left ⟶ C.left}
  {P : D ⥤ (quotientSlice A' C').CoGrothendieck}
  {Q R : D ⥤ (quotientSlice A C).CoGrothendieck}

set_option backward.isDefEq.respectTransparency false in
/-- An arrow out of the second pushforward factors uniquely along the first unit
once its value after the common source torsor is prescribed. -/
theorem normalQuotientPushforward_factor
    (p : NormalQuotientPushforward h a c P Q) (r : NormalQuotientPushforward h a c P R)
    (x : D) {z : (quotientSlice A C).CoGrothendieck} (f : R.obj x ⟶ z) :
    ∃! m : Q.obj x ⟶ z,
      eqToHom (p.overTest x).symm ≫ m.base.left = eqToHom (r.overTest x).symm ≫ f.base.left ∧
      p.unit x ≫ (normalQuotientCarrierMap m).left = r.unit x ≫ (normalQuotientCarrierMap f).left := by
  let F := Over.map h
  let T := F.obj (P.obj x).base
  let E := F.obj (P.obj x).fiber.E
  let π := F.map (P.obj x).fiber.π
  have : Flat π.left := (P.obj x).fiber.isTorsor.isFlat
  have : Surjective π.left := (P.obj x).fiber.isTorsor.isSurjective
  have : LocallyOfFinitePresentation π.left := (P.obj x).fiber.isTorsor.locallyOfFinitePresentation
  have units {L : D ⥤ (quotientSlice A C).CoGrothendieck}
      (s : NormalQuotientPushforward h a c P L) :
      ∃ (b : T ⟶ (L.obj x).base) (u : E ⟶ (L.obj x).fiber.E),
        b.left = eqToHom (s.overTest x).symm ∧ u.left = s.unit x ∧
        u ≫ (L.obj x).fiber.π = π ≫ b := by
    let b : T ⟶ (L.obj x).base := Over.homMk (eqToHom (s.overTest x).symm) (by
      rw [s.overChart, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]; rfl)
    let u : E ⟶ (L.obj x).fiber.E := Over.homMk (s.unit x) (by
      rw [← (L.obj x).fiber.π.w, ← Category.assoc, s.overProjection, Category.assoc,
        s.overChart, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, ← Category.assoc,
        (P.obj x).fiber.π.w]
      rfl)
    exact ⟨b, u, rfl, rfl, Over.OverMorphism.ext (s.overProjection x)⟩
  obtain ⟨b,u,hb,hu,huπ⟩ := units p
  obtain ⟨d,v,hd,hv,hvπ⟩ := units r
  have hb' := conormalScalarMap_over b (T := (P.obj x).base.left) rfl (p.overTest x) (by
    rw [hb, eqToHom_refl, Category.id_comp, eqToHom_trans, eqToHom_refl]; rfl)
  have hc : u ≫ (Q.obj x).fiber.eps = v ≫ (R.obj x).fiber.eps := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.comp_left, hu, hv, p.overCone, r.overCone]
  have trans (W : Over U) (i j : W ⟶ E) (hij : i ≫ π = j ≫ π) :
      ∃ t : W ⟶ A, t • (i ≫ u) = j ≫ u ∧ t • (i ≫ v) = j ≫ v := by
    obtain ⟨Z,rfl,i,j,_,rfl,rfl,-,hij,-⟩ := overMap_three_tests h (P.obj x).fiber.π W i j j hij rfl
    obtain ⟨w,hw,-⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := A') (P.obj x).fiber.π i j hij
    subst j
    simp only [eqToHom_refl, Category.id_comp]
    obtain ⟨t,e,ht,he,hs⟩ := p.equivariant x Z w i
    obtain ⟨t',e',ht',he',hs'⟩ := r.equivariant x Z w i
    have het : t' = t := Over.OverMorphism.ext (ht'.trans ht.symm)
    subst t'
    have heu : e = F.map i ≫ u := Over.OverMorphism.ext (by rw [Over.comp_left, hu]; exact he)
    have hev : e' = F.map i ≫ v := Over.OverMorphism.ext (by rw [Over.comp_left, hv]; exact he')
    subst e e'
    refine ⟨t, Over.OverMorphism.ext ?_, Over.OverMorphism.ext ?_⟩
    · rw [Over.comp_left, hu]
      exact hs.symm
    · rw [Over.comp_left, hv]
      exact hs'.symm
  have H := coverTranslated_slice π (Q.obj x) z b (d ≫ f.base) hb' u
    (v ≫ normalQuotientCarrierMap f) huπ
    (by rw [Category.assoc, (normalQuotientCarrierMap_laws f).1, ← Category.assoc, hvπ, Category.assoc])
    (by rw [Category.assoc, (normalQuotientCarrierMap_laws f).2, hc]) (by
      intro W i j hij
      obtain ⟨t, ht, ht'⟩ := trans W i j hij
      refine ⟨t, ht, ?_⟩
      rw [← Category.assoc i v, ← Category.assoc j v, ← ht']
      exact (quotientSlice_carrier_smul f _ _).symm)
  have iff' (m : Q.obj x ⟶ z) :
      (b ≫ m.base = d ≫ f.base ∧ u ≫ normalQuotientCarrierMap m = v ≫ normalQuotientCarrierMap f) ↔
      (eqToHom (p.overTest x).symm ≫ m.base.left = eqToHom (r.overTest x).symm ≫ f.base.left ∧
       p.unit x ≫ (normalQuotientCarrierMap m).left = r.unit x ≫ (normalQuotientCarrierMap f).left) := by
    rw [← hb, ← hd, ← hu, ← hv]
    exact ⟨fun k => ⟨congrArg Over.Hom.left k.1, congrArg Over.Hom.left k.2⟩,
      fun k => ⟨Over.OverMorphism.ext k.1, Over.OverMorphism.ext k.2⟩⟩
  obtain ⟨m,hm,uniq⟩ := H
  exact ⟨m,(iff' m).mp hm,fun l hl => uniq l ((iff' l).mpr hl)⟩


set_option backward.isDefEq.respectTransparency false in
/-- The two units determine a natural comparison over the identity of the tests. -/
theorem normalQuotientPushforward_iso
    (p : NormalQuotientPushforward h a c P Q) (r : NormalQuotientPushforward h a c P R) :
    ∃ e : Q ⟶ R, ∀ x, (e.app x).base.left = eqToHom ((p.overTest x).trans (r.overTest x).symm) := by
  choose m hm using fun x => (normalQuotientPushforward_factor p r x (𝟙 (R.obj x))).exists
  have hid (z : (quotientSlice A C).CoGrothendieck) : normalQuotientCarrierMap (𝟙 z) = 𝟙 _ :=
    congrArg QuotientStackHom.u ((QuotientStack.pullbackIdIso (G := A) (P := C) z.base).inv_hom_id_app z.fiber)
  have unit (x : D) : p.unit x ≫ (normalQuotientCarrierMap (m x)).left = r.unit x := by
    rw [(hm x).2, hid, Over.id_left, Category.comp_id]
  have nat {x y : D} (f : x ⟶ y) : Q.map f ≫ m y = m x ≫ R.map f := by
    have crit (k : Q.obj x ⟶ R.obj y)
        (hk : p.unit x ≫ (normalQuotientCarrierMap k).left =
          r.unit x ≫ (normalQuotientCarrierMap (R.map f)).left) :
        eqToHom (p.overTest x).symm ≫ k.base.left =
          eqToHom (r.overTest x).symm ≫ (R.map f).base.left := by
      let π := (P.obj x).fiber.π
      have : Flat π.left := (P.obj x).fiber.isTorsor.isFlat
      have : Surjective π.left := (P.obj x).fiber.isTorsor.isSurjective
      have : LocallyOfFinitePresentation π.left := (P.obj x).fiber.isTorsor.locallyOfFinitePresentation
      apply (cancel_epi π.left).mp
      have law {z : (quotientSlice A C).CoGrothendieck} (l : z ⟶ R.obj y) :
          (normalQuotientCarrierMap l).left ≫ (R.obj y).fiber.π.left = z.fiber.π.left ≫ l.base.left :=
        congrArg Over.Hom.left (normalQuotientCarrierMap_laws l).1
      dsimp only [π]
      rw [← Category.assoc, ← p.overProjection, Category.assoc, ← law,
        ← Category.assoc, hk, Category.assoc, law, ← Category.assoc, r.overProjection, Category.assoc]
    apply (normalQuotientPushforward_factor p r x (R.map f)).unique
    · have h1 : p.unit x ≫ (normalQuotientCarrierMap (Q.map f ≫ m y)).left =
          r.unit x ≫ (normalQuotientCarrierMap (R.map f)).left := by
        rw [normalQuotientCarrierMap_comp, Over.comp_left, ← Category.assoc, ← p.naturality,
          Category.assoc, unit, r.naturality]
      exact ⟨crit _ h1, h1⟩
    · have h2 : p.unit x ≫ (normalQuotientCarrierMap (m x ≫ R.map f)).left =
          r.unit x ≫ (normalQuotientCarrierMap (R.map f)).left := by
        rw [normalQuotientCarrierMap_comp, Over.comp_left, ← Category.assoc, unit]
      exact ⟨crit _ h2, h2⟩
  refine ⟨⟨m, fun _ _ f => nat f⟩, fun x => ?_⟩
  change (m x).base.left = _
  apply (cancel_epi (eqToHom (p.overTest x).symm)).mp
  rw [(hm x).1, eqToHom_trans]
  exact Category.comp_id _

open scoped Pseudofunctor.StrongTrans
open TauCeti.AlgebraicGeometry

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A conormal quotient transition with given tangent and cone maps is unique
up to an invertible modification. -/
theorem conormalQuotientTransitionModel_unique {U V : Scheme.{0}}
    {E H : QuasicoherentSheaf U} {E' H' : QuasicoherentSheaf V}
    (d : E ⟶ H) (d' : E' ⟶ H') (h : V ⟶ U)
    (a : ((relativeSpecSymmetricAlgebraAddGrp V).obj (op H')).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X.left)
    (c : ((relativeSpecSymmetricAlgebraAddGrp V).obj (op E')).X.left ⟶
      ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X.left)
    (g g' : (conormalTranslationQuotient d').X.toSchPseudofunctor ⟶
      (conormalTranslationQuotient d).X.toSchPseudofunctor)
    (p : conormalQuotientTransitionModel d d' h a c g)
    (r : conormalQuotientTransitionModel d d' h a c g') : Nonempty (g ≅ g') := by
  let _ := conormalTranslationGrpObjAdapter H'
  let _ := conormalTranslationAction d'
  let _ := conormalTranslationGrpObjAdapter H
  let _ := conormalTranslationAction d
  let A₀ := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op H)).X
  let C₀ := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op E)).X
  let L := conormalQuotientTotal d
  have : L.IsEquivalence := sliceExtensionTotalComparison_isEquivalence (quotientSlice A₀ C₀)
  let G := Pseudofunctor.CoGrothendieck.map g
  let G' := Pseudofunctor.CoGrothendieck.map g'
  obtain ⟨e, he⟩ := normalQuotientPushforward_iso (P := conormalQuotientTotal d')
    (Q := G ⋙ L) (R := G' ⋙ L) (h := h) (a := a) (c := c) p r
  let m : G ⟶ G' :=
    { app := fun x => L.preimage (e.app x)
      naturality := by
        intro x y f
        apply L.map_injective
        rw [L.map_comp, L.map_comp, L.map_preimage, L.map_preimage]
        exact e.naturality f }
  have base (x) : (m.app x).base = 𝟙 x.base := by
    have hb : eqToHom (G.obj x).fiber.2.symm ≫ (L.map (m.app x)).base.left ≫
        eqToHom (G'.obj x).fiber.2 = (m.app x).base :=
      HodgeAtoms.sliceExtensionTotalComparison_map_base_left _ (m.app x)
    rw [← hb]
    dsimp only [m]
    rw [L.map_preimage, he, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl]
    rfl
  have hIso (x) : IsIso (m.app x) :=
    totalCategory_isIso_of_isIso_base (fun T => inferInstance) (m.app x) (by
      rw [base]
      exact ⟨𝟙 x.base, Category.id_comp _, Category.id_comp _⟩)
  have : IsIso m := NatIso.isIso_of_isIso_app m
  exact ⟨strongTransIsoOfCoGrothendieckMapIsoPublic (asIso m) base⟩

end HodgeAtoms.Stack.CotangentLocal
