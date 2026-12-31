module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_cover
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.picard_class_lift
import HodgeAtoms.Nodes.Concepts.bf_cone_points_surjective_over_base.total_category_lifts

public section

universe t

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {S : Scheme.{0}} {F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}}
  [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)] (site : StackBigFlatSite S F)

/-- The maps to a point of the big flat site whose underlying maps of schemes lie in an fppf covering sieve form a
covering sieve. -/
theorem bigFlat_functorPullback_mem (Y : AsSmall.{1} F.CoGrothendieck)
    (R : Sieve ((AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S).obj Y))
    (hR : R ∈ Scheme.fppfTopology (AsSmall.down.obj Y).base.left) :
    R.functorPullback (AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S) ∈
      (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology Y := by
  refine (bigFlat_mem_iff_pushforward_scheme F site Y _).mpr (Scheme.fppfTopology.superset_covering ?_ hR)
  intro Z f hf
  let y : F.CoGrothendieck := AsSmall.down.obj Y
  let T : Over S := Over.mk (f ≫ y.base.hom)
  let g : T ⟶ y.base := Over.homMk f rfl
  let y' : F.CoGrothendieck := ⟨T, (F.map g.op.toLoc).toFunctor.obj y.fiber⟩
  let k : y' ⟶ y := ⟨g, 𝟙 _⟩
  exact ⟨AsSmall.up.obj y', AsSmall.up.map k, 𝟙 Z, hf, (Category.id_comp _).symm⟩

/-- Two maps to a point of the big flat site whose underlying maps of schemes agree up to an isomorphism of the
sources agree up to an isomorphism of the sources. -/
theorem bigFlat_exists_iso {A W V : AsSmall.{1} F.CoGrothendieck} (b : A ⟶ V) (g : W ⟶ V)
    (e : (AsSmall.down.obj A).base.left ≅ (AsSmall.down.obj W).base.left)
    (h : e.hom ≫ ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).map g).base.left =
      ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).map b).base.left) :
    ∃ ρ : A ≅ W, ρ.hom ≫ g = b := by
  have hF : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩) := fun T => inferInstanceAs (IsGroupoid (F.obj ⟨op T.unop⟩))
  let a' := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).map b
  let g' := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).map g
  let r₀ : (AsSmall.down.obj A).base ≅ (AsSmall.down.obj W).base :=
    Over.isoMk e (by
      rw [← Over.w g'.base, ← Over.w a'.base, ← Category.assoc]
      exact congrArg (· ≫ _) h)
  obtain ⟨r, hr, hrg⟩ := totalCategory_exists_lift hF a' g' r₀.hom (Over.OverMorphism.ext h)
  have : IsIso r := totalCategory_isIso_of_isIso_base hF r (hr ▸ inferInstance)
  let ρ := asIso r
  exact ⟨AsSmall.up.mapIso ρ, congrArg (fun k => AsSmall.up.map k) hrg⟩

variable {J : GrothendieckTopology (AsSmall.{1} F.CoGrothendieck)}
  (hJ : J = (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology)
  [HasSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
  [∀ U, HasWeakSheafify (J.over U) (Type 1)] [∀ U, (J.over U).WEqualsLocallyBijective (Type 1)]
  [HasDerivedCategory.{t} (Sheaf J AddCommGrpCat.{1})]

omit [J.WEqualsLocallyBijective AddCommGrpCat.{1}] in
/-- The restriction of the class of the image of a point of a stack is the class of the image of a point. -/
theorem pointClass_map (P : DerivedCategory (Sheaf J AddCommGrpCat.{1}))
    {Pic : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat} (hN : IsPicardStackOf P Pic)
    {C : StackInGroupoids.{0}} (M : C.toSchPseudofunctor.CoGrothendieck ⥤ Pic.CoGrothendieck)
    (hM : M ⋙ Pseudofunctor.CoGrothendieck.forget _ ⋙ AsSmall.down ⋙
        Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S ≅
      Pseudofunctor.CoGrothendieck.forget C.toSchPseudofunctor)
    {W' W : AsSmall.{1} F.CoGrothendieck} (g : W' ⟶ W)
    (l : ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P).obj.obj (op W))
    (h : ∃ y : C.toSchPseudofunctor.CoGrothendieck, ∃ ρ : (M.obj y).base ≅ W,
      picardPointClass P hN (M.obj y) =
        ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P).obj.map ρ.hom.op l) :
    ∃ y : C.toSchPseudofunctor.CoGrothendieck, ∃ ρ : (M.obj y).base ≅ W',
      picardPointClass P hN (M.obj y) =
        ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P).obj.map ρ.hom.op
          (((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P).obj.map g.op l) := by
  let H := ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P).obj
  let Φ := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙ Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S
  have comp : ∀ {a b c : (AsSmall.{1} F.CoGrothendieck)} (α : a ⟶ b) (β : b ⟶ c) (s : H.obj (op c)),
      H.map (α ≫ β).op s = H.map α.op (H.map β.op s) := fun α β s =>
    ConcreteCategory.congr_hom (H.map_comp β.op α.op) s
  obtain ⟨y, ρ, hρ⟩ := h
  let f : Φ.obj W' ⟶ y.base := Φ.map (g ≫ ρ.inv) ≫ hM.hom.app y
  let y' : C.toSchPseudofunctor.CoGrothendieck := ⟨Φ.obj W', (C.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y.fiber⟩
  let k : y' ⟶ y := ⟨f, 𝟙 _⟩
  have nat : Φ.map (M.map k).base ≫ hM.hom.app y = hM.hom.app y' ≫ Φ.map (g ≫ ρ.inv) ≫ hM.hom.app y :=
    hM.hom.naturality k
  have hb : hM.hom.app y' ≫ Φ.map (g ≫ ρ.inv) = Φ.map (M.map k).base :=
    (cancel_mono (hM.hom.app y)).mp ((Category.assoc _ _ _).trans nat.symm)
  obtain ⟨ρ', hρ'⟩ := bigFlat_exists_iso (M.map k).base (g ≫ ρ.inv) (hM.app y') hb
  refine ⟨y', ρ', (picardPointClass_of_hom P hN (M.map k)).trans ?_⟩
  refine (congrArg (H.map (M.map k).base.op) hρ).trans ?_
  rw [← hρ', ← comp, ← comp, Category.assoc, Category.assoc, ρ.inv_hom_id, Category.comp_id]

include site hJ in
/-- Let the total category of a stack `N` be equivalent to that of the Picard stack of `P`, over the underlying
schemes, and let every point of `N` come locally from points with a property `Q`. Every section of the first homology
of `P` is locally the class of the image of a point with the property `Q`. -/
theorem exists_local_pointClass (P : DerivedCategory (Sheaf J AddCommGrpCat.{1}))
    {Pic : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat} (hN : IsPicardStackOf P Pic)
    {N : StackInGroupoids.{0}} (M : N.toSchPseudofunctor.CoGrothendieck ≌ Pic.CoGrothendieck)
    (hM : M.functor ⋙ Pseudofunctor.CoGrothendieck.forget _ ⋙ AsSmall.down ⋙
        Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S ≅
      Pseudofunctor.CoGrothendieck.forget N.toSchPseudofunctor)
    (Q : N.toSchPseudofunctor.CoGrothendieck → Prop)
    (hQ : ∀ n : N.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology n.base,
      ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ n.base), R f →
        ∃ (z : N.toSchPseudofunctor.obj ⟨op T⟩) (k : (⟨T, z⟩ : N.toSchPseudofunctor.CoGrothendieck) ⟶ n),
          Q ⟨T, z⟩ ∧ k.base = f)
    (V : AsSmall.{1} F.CoGrothendieck)
    (l : ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P).obj.obj (op V)) :
    ∃ R ∈ J V, ∀ ⦃W : AsSmall.{1} F.CoGrothendieck⦄ (g : W ⟶ V), R g →
      ∃ n : N.toSchPseudofunctor.CoGrothendieck, Q n ∧ ∃ ρ : (M.functor.obj n).base ≅ W,
        picardPointClass P hN (M.functor.obj n) =
          ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P).obj.map ρ.hom.op
            (((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P).obj.map g.op l) := by
  let H := ((DerivedCategory.homologyFunctor (Sheaf J AddCommGrpCat.{1}) 1).obj P).obj
  let Φ := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _) ⋙ Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S
  have comp : ∀ {a b c : (AsSmall.{1} F.CoGrothendieck)} (α : a ⟶ b) (β : b ⟶ c) (s : H.obj (op c)),
      H.map (α ≫ β).op s = H.map α.op (H.map β.op s) := fun α β s =>
    ConcreteCategory.congr_hom (H.map_comp β.op α.op) s
  have square : ∀ {a a' b b' c : Scheme.{0}} (i' : a' ≅ b') (i : a ≅ b) (e : a ≅ c) (u : a' ⟶ a) (v : b' ⟶ b) (g : b' ⟶ c),
      u ≫ i.hom = i'.hom ≫ v → v = g ≫ e.inv ≫ i.hom → i'.hom ≫ g = u ≫ e.hom := by
    intro a a' b b' c i' i e u v g h h'
    rw [← cancel_mono e.inv, ← cancel_mono i.hom]
    simp [h, h']
  obtain ⟨S₁, hS₁, h₁⟩ := exists_local_picardPointClass P hN V l
  have key : ∀ ⦃W : AsSmall.{1} F.CoGrothendieck⦄ (g : W ⟶ V), S₁ g →
      ∃ R ∈ J W, ∀ ⦃W' : AsSmall.{1} F.CoGrothendieck⦄ (g' : W' ⟶ W), R g' →
        ∃ n : N.toSchPseudofunctor.CoGrothendieck, Q n ∧ ∃ ρ : (M.functor.obj n).base ≅ W',
          picardPointClass P hN (M.functor.obj n) = H.map ρ.hom.op (H.map g'.op (H.map g.op l)) := by
    intro W g hg
    obtain ⟨x, hx⟩ := h₁ g hg
    let X : Pic.CoGrothendieck := ⟨W, x⟩
    let n := M.inverse.obj X
    let ε : M.functor.obj n ≅ X := M.counitIso.app X
    let ε₀ : (M.functor.obj n).base ≅ W := (Pseudofunctor.CoGrothendieck.forget Pic).mapIso ε
    let β : Φ.obj W ≅ n.base := (Φ.mapIso ε₀).symm ≪≫ hM.app n
    obtain ⟨R, hR, hz⟩ := hQ n
    refine ⟨(R.pullback β.hom).functorPullback Φ, ?_, fun W' g' hg' => ?_⟩
    · rw [hJ]
      exact bigFlat_functorPullback_mem site W _ (Scheme.fppfTopology.pullback_stable β.hom hR)
    obtain ⟨z, k, hQz, hk⟩ := hz (Φ.map g' ≫ β.hom) hg'
    let n' : N.toSchPseudofunctor.CoGrothendieck := ⟨Φ.obj W', z⟩
    let b : (M.functor.obj n').base ⟶ W := (M.functor.map k ≫ ε.hom).base
    have nat : Φ.map (M.functor.map k).base ≫ hM.hom.app n = hM.hom.app n' ≫ k.base := hM.hom.naturality k
    have hb : hM.hom.app n' ≫ Φ.map g' = Φ.map b := by
      have e : Φ.map b = Φ.map (M.functor.map k).base ≫ Φ.map ε₀.hom := Φ.map_comp (M.functor.map k).base ε₀.hom
      exact (square (hM.app n') (hM.app n) (Φ.mapIso ε₀) _ _ _ nat hk).trans e.symm
    obtain ⟨ρ, hρ⟩ := bigFlat_exists_iso b g' (hM.app n') hb
    refine ⟨n', hQz, ρ, ?_⟩
    refine (picardPointClass_of_hom P hN (M.functor.map k ≫ ε.hom)).trans ?_
    refine (congrArg (H.map b.op) hx).trans ?_
    rw [← hρ]
    exact comp ρ.hom g' _
  choose! S₂ hS₂ h₂ using key
  refine ⟨Sieve.bind S₁.arrows (fun W g _ => S₂ g), J.bind_covering hS₁ (fun W g hg => hS₂ g hg), ?_⟩
  rintro W' _ ⟨W, g', g, hg, hg', rfl⟩
  obtain ⟨n, hn, ρ, hρ⟩ := h₂ g hg g' hg'
  exact ⟨n, hn, ρ, hρ.trans (congrArg (H.map ρ.hom.op) (comp g' g l).symm)⟩

end HodgeAtoms.Stack
