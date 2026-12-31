module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marks_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.etale_differentials
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.def.stack_layer.representable_open_immersion_is_etale
import HodgeAtoms.Nodes.def.stack_layer.representable_with.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.fixed_stack_conormal_moving_differentials.dm_of_closed_immersion
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.change.stack_section_cotangent_module.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp
import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_base_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marks_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.intro.api
public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open TauCeti.Stack.twoFiberProduct (fst snd)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β

/-- On arrows, the functor on Grothendieck constructions induced by a composite of strong transformations acts by applying the two induced functors in order. -/
theorem qrrMapVcompArrow {C : Type*} [Category* C]
    {F G H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{0, 1}} (α : F ⟶ G) (β : G ⟶ H)
    {x y : F.CoGrothendieck} (f : x ⟶ y) :
    (Pseudofunctor.CoGrothendieck.map (α ≫ β)).map f =
      (Pseudofunctor.CoGrothendieck.map β).map ((Pseudofunctor.CoGrothendieck.map α).map f) := by
  have h := (Pseudofunctor.CoGrothendieck.mapCompIso α β).hom.naturality f
  change (Pseudofunctor.CoGrothendieck.map (α ≫ β)).map f ≫ eqToHom rfl =
    eqToHom rfl ≫ (Pseudofunctor.CoGrothendieck.map β).map
      ((Pseudofunctor.CoGrothendieck.map α).map f) at h
  simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using h

/-- An isomorphism of two pulled back stable map families that preserves a mark identifies the two pulled back cotangent modules at the mark. -/
theorem qrrMatchingSectionIso {F A : SmoothProjectiveComplexVariety}
    {n : ℕ} {β : H₂(F)} {d : H₂(A)}
    (t : Fin n)
    {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (x : StackInGroupoids.Hom Q M(F,n,β).X)
    (g : StackInGroupoids.Hom Q M(A,n,d).X)
    (L : CoGrothendieck.map x ⋙ stableMapCurve F n β ⟶ CoGrothendieck.map g ⋙ stableMapCurve A n d)
    (hl : ∀ z, L.app z ≫ stableMapCurveBase ((CoGrothendieck.map g).obj z) =
      stableMapCurveBase ((CoGrothendieck.map x).obj z))
    (hi : ∀ z, IsIso (L.app z))
    (hmark : ∀ z, (stableMapCurveMark t ((CoGrothendieck.map x).obj z)).1 ≫ L.app z =
      (stableMapCurveMark t ((CoGrothendieck.map g).obj z)).1)
    {hX : IsDeligneMumford M(F,n,β).X} {hM : IsDeligneMumford M(A,n,d).X}
    (p : StableMapMarkedCotangentPresentation F n β hX)
    (q : StableMapMarkedCotangentPresentation A n d hM) :
    Nonempty (rationalSectionPullbackTarget g hQ hM
        (stableMapPsiPowerCotangentModule A n d hM q t) ≅
      rationalSectionPullbackTarget x hQ hX (stableMapPsiPowerCotangentModule F n β hX p t)) := by
  obtain ⟨A₁, e₁, -⟩ := exists_presentation_sections p
  obtain ⟨A₂, e₂, -⟩ := exists_presentation_sections q
  obtain ⟨r₁⟩ := p.section_comp_proj_iso t
  obtain ⟨r₂⟩ := q.section_comp_proj_iso t
  obtain ⟨t₁, t₂, V, u₁, u₂, s, o₁, o₂, ⟨i⟩, ⟨j₁⟩, ⟨j₂⟩, ⟨d₁⟩, ⟨d₂⟩⟩ :=
    qrrMarkedBaseChangeOpen x g p.π q.π (p.σ t) (q.σ t) r₁ r₂
      (stableMapCurve F n β) stableMapCurveBase stableMapCurve_isPullback
      (stableMapCurve A n d) stableMapCurveBase stableMapCurve_isPullback A₁ A₂
      (stableMapCurveMark t) (stableMapCurveMark t)
      (fun T m θ => e₁ T m t θ) (fun T m θ => e₂ T m t θ) L hl
      hi (fun T m => hmark ⟨T,m⟩)
  have hP₁ := dmStackFibreProduct_isDeligneMumford x p.π hQ hX p.hU
  have hP₂ := dmStackFibreProduct_isDeligneMumford g q.π hQ hM q.hU
  obtain ⟨a⟩ := section_pullback_cotangent p t hQ hP₁ x (fst.{1, 0} x p.π) (snd.{1, 0} x p.π)
    (isTwoCartesian_snd_fst x p.π) t₁ d₁
  obtain ⟨b⟩ := section_pullback_cotangent q t hQ hP₂ g (fst.{1, 0} g q.π) (snd.{1, 0} g q.π)
    (isTwoCartesian_snd_fst g q.π) t₂ d₂
  obtain ⟨c⟩ := stackSectionCotangentModule_iso_of_common_open hQ hP₁ hP₂ (fst.{1, 0} x p.π)
    (fst.{1, 0} g q.π) u₁ u₂ s t₁ t₂ o₁ o₂ i j₁ j₂
  exact ⟨b ≪≫ (SheafOfModules.restrictScalars.{1} (structureSheafComparison Q).inv).mapIso c ≪≫
    a.symm⟩

/-- A map of families over identified bases preserving a marked section also preserves its transport to the common test scheme. -/
theorem qrrFamilyBaseMark {S T R X Y : Scheme.{0}} {x : X ⟶ S} {y : Y ⟶ T}
    {u : S ⟶ X} {v : T ⟶ Y} {f : X ⟶ Y} {g : S ⟶ T}
    (hs : S = R) (ht : T = R) (hg : ∃ h, g = eqToHom h)
    (hb : f ≫ y = x ≫ g) (hm : u ≫ f = g ≫ v) :
    f ≫ y ≫ eqToHom ht = x ≫ eqToHom hs ∧
      (eqToHom hs.symm ≫ u) ≫ f = eqToHom ht.symm ≫ v := by
  obtain ⟨h,rfl⟩ := hg
  constructor
  · rw [← Category.assoc, hb, Category.assoc, eqToHom_trans]
  · rw [Category.assoc, hm, ← Category.assoc, eqToHom_trans]

/-- A transformation of families on a stack over another stack induces a transformation on every test stack, with the same components. -/
theorem qrrFamilyWhisker {Q M N : SchPseudofunctor.{0}} (x : Q ⟶ M) (p : M ⟶ N)
    (X : M.CoGrothendieck ⥤ Scheme.{0}) (Y : N.CoGrothendieck ⥤ Scheme.{0})
    (a : ∀ z, X.obj z ⟶ z.base) (b : ∀ z, Y.obj z ⟶ z.base)
    (s : ∀ z, z.base ⟶ X.obj z) (t : ∀ z, z.base ⟶ Y.obj z)
    (h : ∃ c : ∀ z, X.obj z ≅ Y.obj ((CoGrothendieck.map p).obj z),
      (∀ z, (c z).hom ≫ b ((CoGrothendieck.map p).obj z) = a z) ∧
      (∀ z, s z ≫ (c z).hom = t ((CoGrothendieck.map p).obj z)) ∧
      ∀ z w (f : z ⟶ w), (c z).hom ≫ Y.map ((CoGrothendieck.map p).map f) = X.map f ≫ (c w).hom) :
    ∃ L : CoGrothendieck.map x ⋙ X ⟶ CoGrothendieck.map (x ≫ p) ⋙ Y,
      (∀ z, L.app z ≫ b ((CoGrothendieck.map (x ≫ p)).obj z) = a ((CoGrothendieck.map x).obj z)) ∧
      (∀ z, IsIso (L.app z)) ∧
      ∀ z, s ((CoGrothendieck.map x).obj z) ≫ L.app z = t ((CoGrothendieck.map (x ≫ p)).obj z) := by
  obtain ⟨c,hb,hm,hn⟩ := h
  refine ⟨{ app := fun z => (c ((CoGrothendieck.map x).obj z)).hom, naturality := ?_ },
    fun z => hb _, fun z => (c _).isIso_hom, fun z => hm _⟩
  intro z w f
  have he := qrrMapVcompArrow x p f
  exact (hn _ _ ((CoGrothendieck.map x).map f)).symm.trans
    (congrArg ((c ((CoGrothendieck.map x).obj z)).hom ≫ ·)
      (congrArg (fun a => Y.map a) he.symm))

/-- Naturally isomorphic families of marked maps whose base maps are the given identifications have isomorphic pointed source curves after identifying the bases. -/
theorem qrrTransportFamily {Y A : SmoothProjectiveComplexVariety} {n : ℕ}
    {M N : SchPseudofunctor.{0}} (j : Y.over ⟶ A.over)
    (L : M.CoGrothendieck ⥤ CoGrothendieck (markedMapSlicePseudofunctor Y.structureMap n))
    (p : M ⟶ N)
    (R : N.CoGrothendieck ⥤ CoGrothendieck (markedMapSlicePseudofunctor A.structureMap n))
    (a : ∀ z, (L.obj z).base.left = z.base)
    (b : ∀ z, (R.obj z).base.left = z.base)
    (hp :
  let L := L
  let R := CoGrothendieck.map p ⋙ R
  ∃ (c : ∀ z, (L.obj z).fiber.of.obj.curve.total ≅ (R.obj z).fiber.of.obj.curve.total)
    (b : ∀ z, (L.obj z).base ≅ (R.obj z).base),
    (∀ z, ∃ h, (b z).hom.left = eqToHom h) ∧
    (∀ z, (c z).hom ≫ (R.obj z).fiber.of.obj.curve.toBase =
      (L.obj z).fiber.of.obj.curve.toBase ≫ (b z).hom.left) ∧
    (∀ z i, (L.obj z).fiber.of.obj.curve.marking i ≫ (c z).hom =
      (b z).hom.left ≫ (R.obj z).fiber.of.obj.curve.marking i) ∧
    (∀ z, (c z).hom ≫ (R.obj z).fiber.of.obj.map ≫ pullback.fst A.structureMap (R.obj z).base.hom =
      (L.obj z).fiber.of.obj.map ≫ pullback.fst Y.structureMap (L.obj z).base.hom ≫ j.left) ∧
    (∀ z w (f : z ⟶ w), (c z).hom ≫ markedMapCurveMap (R.map f) =
      markedMapCurveMap (L.map f) ≫ (c w).hom)) (t : Fin n)
    (X : M.CoGrothendieck ⥤ Scheme.{0}) (Z : N.CoGrothendieck ⥤ Scheme.{0})
    (hX : X = { obj := fun z => (L.obj z).fiber.of.obj.curve.total
                map := fun f => markedMapCurveMap (L.map f)
                map_id := by intro z; rw [L.map_id, markedMapCurveMap_id]
                map_comp := by intros; rw [L.map_comp, markedMapCurveMap_comp] })
    (hZ : Z = { obj := fun z => (R.obj z).fiber.of.obj.curve.total
                map := fun f => markedMapCurveMap (R.map f)
                map_id := by intro z; rw [R.map_id, markedMapCurveMap_id]
                map_comp := by intros; rw [R.map_comp, markedMapCurveMap_comp] })
    (u : ∀ z, X.obj z ⟶ z.base) (v : ∀ z, Z.obj z ⟶ z.base)
    (m : ∀ z : M.CoGrothendieck, z.base ⟶ X.obj z) (l : ∀ z : N.CoGrothendieck, z.base ⟶ Z.obj z)
    (hu : HEq u (fun z => (L.obj z).fiber.of.obj.curve.toBase ≫ eqToHom (a z)))
    (hv : HEq v (fun z => (R.obj z).fiber.of.obj.curve.toBase ≫ eqToHom (b z)))
    (hmk : HEq m (fun z => eqToHom (a z).symm ≫ (L.obj z).fiber.of.obj.curve.marking t))
    (hl : HEq l (fun z => eqToHom (b z).symm ≫ (R.obj z).fiber.of.obj.curve.marking t)) 
    {Q : SchPseudofunctor.{0}} (x : Q ⟶ M) :
    ∃ J : CoGrothendieck.map x ⋙ X ⟶ CoGrothendieck.map (x ≫ p) ⋙ Z,
      (∀ z, J.app z ≫ v ((CoGrothendieck.map (x ≫ p)).obj z) = u ((CoGrothendieck.map x).obj z)) ∧
      (∀ z, IsIso (J.app z)) ∧
      ∀ z, m ((CoGrothendieck.map x).obj z) ≫ J.app z = l ((CoGrothendieck.map (x ≫ p)).obj z) := by
  apply qrrFamilyWhisker x p X Z u v m l
  subst X Z
  have := eq_of_heq hu
  subst u
  have := eq_of_heq hv
  subst v
  have := eq_of_heq hmk
  subst m
  have := eq_of_heq hl
  subst l
  obtain ⟨c,i,hb,hc,hm,_,hn⟩ := hp
  have hh := fun z => qrrFamilyBaseMark (a z) (b ((CoGrothendieck.map p).obj z)) (hb z) (hc z) (hm z t)
  exact ⟨c, fun z => (hh z).1, fun z => (hh z).2, hn⟩

/-- A postcomposition of stable maps that preserves the marked family identifies the pulled-back cotangent modules on any Deligne–Mumford test stack. -/
theorem qrrPostcompCotangent {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over}
    {n : ℕ} {β : H₂(F)} {d : H₂(A)} {post : StackOver.Hom M(F,n,β) M(A,n,d)}
    (hp : QrrFlowGRRPostcomp j post) (t : Fin n)
    {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (x : StackInGroupoids.Hom Q M(F,n,β).X)
    {hX : IsDeligneMumford M(F,n,β).X} {hM : IsDeligneMumford M(A,n,d).X}
    (p : StableMapMarkedCotangentPresentation F n β hX)
    (q : StableMapMarkedCotangentPresentation A n d hM) :
    Nonempty (rationalSectionPullbackTarget (x.vcomp post.left) hQ hM
        (stableMapPsiPowerCotangentModule A n d hM q t) ≅
      rationalSectionPullbackTarget x hQ hX (stableMapPsiPowerCotangentModule F n β hX p t)) := by
  unfold QrrFlowGRRPostcomp at hp
  have data := qrrTransportFamily (M := M(F,n,β).X.toSchPseudofunctor) (N := M(A,n,d).X.toSchPseudofunctor) j (stableMapFamily F n β)
    post.left (stableMapFamily A n d)
    stableMapFamily_base stableMapFamily_base hp t
    (stableMapCurve F n β) (stableMapCurve A n d) rfl rfl
    stableMapCurveBase stableMapCurveBase
    (fun z => (stableMapCurveMark t z).1)
    (fun z => (stableMapCurveMark t z).1)
    HEq.rfl HEq.rfl HEq.rfl HEq.rfl

    x
  obtain ⟨L, hl, hi, hm⟩ := data
  exact qrrMatchingSectionIso t hQ x (x.vcomp post.left) L hl hi hm p q

end HodgeAtoms
