module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_relation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.stacks_keel_mori_hodge_bridge
public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
open HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "D" => Spec (CommRingCat.of (DualNumber ℂ))

theorem seidelAtlasThin {C : Type*} [Category* C] {W U R : Scheme.{0}}
    (t s : R ⟶ U) (P : (schemeStack U).toSchPseudofunctor.obj ⟨op W⟩ ⥤ C)
    (j : ∀ w : W ⟶ R, P.obj ⟨⟨w ≫ t⟩⟩ ≅ P.obj ⟨⟨w ≫ s⟩⟩)
    (hu : ∀ u v : W ⟶ R, u ≫ t = v ≫ t → u ≫ s = v ≫ s → u = v)
    (a b : W ⟶ U)
    (hex : ∀ e : P.obj ⟨⟨a⟩⟩ ≅ P.obj ⟨⟨b⟩⟩,
      ∃ r : W ⟶ R, ∃ (ht : r ≫ t = a) (hs : r ≫ s = b),
        (j r).hom = P.map (eqToHom (congrArg (fun u => (⟨⟨u⟩⟩ :
          (schemeStack U).toSchPseudofunctor.obj ⟨op W⟩)) ht)) ≫ e.hom ≫
          P.map (eqToHom (congrArg (fun u => (⟨⟨u⟩⟩ :
          (schemeStack U).toSchPseudofunctor.obj ⟨op W⟩)) hs.symm))) :
    Subsingleton (P.obj ⟨⟨a⟩⟩ ≅ P.obj ⟨⟨b⟩⟩) := by
  refine ⟨fun e e' => ?_⟩
  obtain ⟨r, ht, hs, he⟩ := hex e
  obtain ⟨r', ht', hs', he'⟩ := hex e'
  have hh := hu r r' (ht.trans ht'.symm) (hs.trans hs'.symm)
  subst r'
  apply Iso.ext
  subst a b
  simpa using he.symm.trans he'

theorem seidelAtlasArrows {U R Y W : Scheme.{0}} (f : U ⟶ Y)
    (t s : R ⟶ U) (c : t ≫ f = s ≫ f) [IsIso (pullback.lift t s c)]
    (a b : W ⟶ U) (h : a ≫ f = b ≫ f) :
    ∃! w : W ⟶ R, w ≫ t = a ∧ w ≫ s = b := by
  let l := pullback.lift t s c
  have ht : l ≫ pullback.fst f f = t := pullback.lift_fst _ _ _
  have hs : l ≫ pullback.snd f f = s := pullback.lift_snd _ _ _
  refine ⟨pullback.lift a b h ≫ inv l, ⟨?_,?_⟩, ?_⟩
  · rw [← ht, Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_fst]
  · rw [← hs, Category.assoc, IsIso.inv_hom_id_assoc, pullback.lift_snd]
  · rintro v ⟨ht',hs'⟩
    apply (cancel_mono l).mp
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    apply pullback.hom_ext
    · rw [Category.assoc,ht,ht',pullback.lift_fst]
    · rw [Category.assoc,hs,hs',pullback.lift_snd]

set_option cleanup.letToHave false in
theorem seidelAtlasRelation (X : StackOver S)
    (hDM : IsDeligneMumford X.X) (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (U : Over S) (p : StackOver.Hom ⟨schemeStack U.left, schemeStackMap U.hom⟩ X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p.left)
    {Y : Scheme.{0}} (q : Y ⟶ S) (f : U.left ⟶ Y)
    (hf : f ≫ q = U.hom) [LocallyOfFiniteType U.hom] [LocallyOfFiniteType f] :
    let A := fun {W : Scheme.{0}} (a : W ⟶ U.left) =>
      (p.left.app ⟨op W⟩).toFunctor.obj ⟨⟨a⟩⟩
    (∀ {W : Scheme.{0}} (a b : W ⟶ U.left), (A a ≅ A b) → a ≫ f = b ≫ f) →
    (∀ a b : S ⟶ U.left, a ≫ U.hom = 𝟙 S → a ≫ f = b ≫ f →
      Nonempty (A a ≅ A b) ∧ Subsingleton (A a ⟶ A b)) →
    (∀ a b : D ⟶ U.left, a ≫ U.hom = Stacks.AlgebraicGeometry.dualNumberToBase ℂ →
      a ≫ f = b ≫ f → Nonempty (A a ≅ A b)) →
    ∀ {W : Scheme.{0}} (a b : W ⟶ U.left), a ≫ f = b ≫ f →
      Nonempty (A a ≅ A b) ∧ Subsingleton (A a ≅ A b) := by
  intro A he hc hd
  obtain ⟨R,s,t,_,d,_,j,ds,dt,_,_,_,_,_,_,_,_,_,_,ht,_,_,hex,hu,_⟩ :=
    StacksKeelMoriHodgeBridge.etaleGroupoidScheme_of_etaleAtlas X hDM hSep U p hp
  have c : t.left ≫ f = s.left ≫ f := by
    have h := he _ _ (j (𝟙 R.left))
    simpa using h
  have hmono (u v : S ⟶ R.left) (h : (u ≫ t.left) ≫ U.hom = 𝟙 S)
      (a : u ≫ t.left = v ≫ t.left) (b : u ≫ s.left = v ≫ s.left) : u = v := by
    apply hu a b
    apply (hc (u ≫ t.left) (v ≫ s.left) h ?_).2.elim
    rw [a, Category.assoc, Category.assoc,c]
  have hi : IsIso (pullback.lift t.left s.left c) := by
    apply seidelRelationIso U.hom q f hf t.left s.left d.left
      (congrArg Over.Hom.left dt) (congrArg Over.Hom.left ds) hmono _ c
    · intro a b h eq
      obtain ⟨i⟩ := (hc a b h eq).1
      obtain ⟨w,t',s',_⟩ := hex a b i
      exact ⟨w,t',s'⟩
    · intro a b h eq
      obtain ⟨i⟩ := hd a b h eq
      obtain ⟨w,t',s',_⟩ := hex a b i
      exact ⟨w,t',s'⟩
  intro W a b h
  constructor
  · obtain ⟨w,⟨ht',hs'⟩,_⟩ := seidelAtlasArrows f t.left s.left c a b h
    subst a b
    exact ⟨j w⟩
  · refine seidelAtlasThin t.left s.left (p.left.app ⟨op W⟩).toFunctor j ?_ a b (hex a b)
    intro u v tu su
    apply (cancel_mono (pullback.lift t.left s.left c)).mp
    apply pullback.hom_ext <;> simp [tu,su]

end HodgeAtoms
