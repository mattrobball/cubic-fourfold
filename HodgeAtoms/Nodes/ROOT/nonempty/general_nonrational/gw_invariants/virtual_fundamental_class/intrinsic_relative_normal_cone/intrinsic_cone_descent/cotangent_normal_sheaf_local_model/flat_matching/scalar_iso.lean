module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.ringmap_sections
public section
open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open CategoryTheory.Sheaf
universe w
variable {D : Type w} [SmallCategory D] {J : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B C : Sheaf J CommRingCat.{w}}

/-- A faithful functor reflecting isomorphisms lifts a natural isomorphism
once each of its components admits a lift. -/
theorem exists_iso_of_map_components {U V W : Type*} [Category* U] [Category* V] [Category* W]
    (G R : U ⥤ V) (F : V ⥤ W) [F.Faithful] [F.ReflectsIsomorphisms]
    (e : G ⋙ F ≅ R ⋙ F)
    (h : ∀ M, ∃ m : G.obj M ⟶ R.obj M, F.map m = e.hom.app M) :
    ∃ j : G ≅ R, ∀ M, F.map (j.hom.app M) = e.hom.app M := by
  let j : G ⟶ R := {
    app M := (h M).choose
    naturality := by
      intro M N f
      apply F.map_injective
      rw [Functor.map_comp, Functor.map_comp, (h M).choose_spec, (h N).choose_spec]
      exact e.hom.naturality f }
  have hi : IsIso j := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ j ?_
    intro M
    have : IsIso (F.map (j.app M)) := by
      change IsIso (F.map (h M).choose)
      rw [(h M).choose_spec]
      infer_instance
    exact isIso_of_reflects_iso _ F
  exact ⟨asIso j, fun M => (h M).choose_spec⟩

omit [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- A comparison of the underlying sheaves of two module functors lifts to
a natural isomorphism when each component acts linearly on sections. -/
theorem moduleIso_of_section_components
    (G R : SheafOfModules.{w} (ringCatSheaf C) ⥤ SheafOfModules.{w} (ringCatSheaf B)) :
    let F := SheafOfModules.toSheaf (ringCatSheaf B) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    ∀ (he : G ⋙ F ≅ R ⋙ F),
      (∀ M, ∃ m : G.obj M ⟶ R.obj M, ∀ V (x : (G.obj M).val.obj V),
        (m.val.app V).hom x = (he.hom.app M).hom.app V x) →
      ∃ j : G ≅ R, ∀ M V (x : (G.obj M).val.obj V),
        (j.hom.app M).val.app V x = (he.hom.app M).hom.app V x := by
  intro F he h₀
  have h (M) : ∃ m : G.obj M ⟶ R.obj M, F.map m = he.hom.app M := by
    obtain ⟨m, hm⟩ := h₀ M
    refine ⟨m, ?_⟩
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext V
    exact ConcreteCategory.hom_ext _ _ (hm V)
  obtain ⟨j, hj⟩ := exists_iso_of_map_components G R F he h
  refine ⟨j, fun M V x => ?_⟩
  exact congrArg (fun p => p.hom.app V x) (hj M)

omit [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- A direct image over the identity with the prescribed linear action on
sections is naturally isomorphic to restriction of scalars. -/
theorem ringMap_restrictScalarsIso (b : B ⟶ C)
    (G : SheafOfModules.{w} (ringCatSheaf C) ⥤ SheafOfModules.{w} (ringCatSheaf B)) :
    let F := SheafOfModules.toSheaf (ringCatSheaf B) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let H := SheafOfModules.toSheaf (ringCatSheaf C) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let R := SheafOfModules.restrictScalars.{w}
      ((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map b)
    let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map b ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app (ringCatSheaf C)
    ∀ (e : G ⋙ F ≅ H),
      (∀ M, ∃ m : G.obj M ⟶ (SheafOfModules.pushforward.{w} (F := 𝟭 D) ψ).obj M,
        ∀ V (x : (G.obj M).val.obj V), (m.val.app V).hom x = (e.hom.app M).hom.app V x) →
      ∃ j : G ≅ R, ∀ M V (x : (G.obj M).val.obj V),
        (j.hom.app M).val.app V x = (e.hom.app M).hom.app V x := by
  intro F H R ψ e h
  exact moduleIso_of_section_components G R e h
end HodgeAtoms.Stack
