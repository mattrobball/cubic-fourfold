module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel

public section
open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D]
    {F G : LocallyDiscrete C ⥤ᵖ Cat}

/-- Transport an object over an isomorphism of labels. -/
theorem labelledPrecomp_iso (hF : ∀ c, IsGroupoid (F.obj ⟨c⟩))
    (x : F.Grothendieck) {c : C} (e : x.base ≅ c) :
    ∃ y : F.obj ⟨c⟩, ∃ k : x ≅ (⟨c, y⟩ : F.Grothendieck), k.hom.base = e.hom := by
  let y : F.Grothendieck := ⟨c, (F.map e.hom.toLoc).toFunctor.obj x.fiber⟩
  let f : x ⟶ y := ⟨e.hom, 𝟙 _⟩
  let r := (F.mapComp e.hom.toLoc e.inv.toLoc).hom.toNatTrans.app x.fiber ≫
    (F.map e.inv.toLoc).toFunctor.map f.fiber
  let h : (F.map (e.hom ≫ e.inv).toLoc).toFunctor.obj x.fiber =
      (F.map (𝟙 x.base).toLoc).toFunctor.obj x.fiber := by rw [e.hom_inv_id]
  let g : y ⟶ x := ⟨e.inv, inv r ≫ eqToHom h ≫ (F.mapId ⟨x.base⟩).hom.toNatTrans.app x.fiber⟩
  have fg : f ≫ g = 𝟙 x := by
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ e.hom_inv_id ?_
    rw [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber, ← Category.assoc _ _ g.fiber]
    change eqToHom h.symm ≫ r ≫ inv r ≫ eqToHom h ≫ (F.mapId ⟨x.base⟩).hom.toNatTrans.app x.fiber = _
    rw [IsIso.hom_inv_id_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl
  have gf : g ≫ f = 𝟙 y := by
    apply groth_cancel f _ _ e.inv_hom_id
    rw [← Category.assoc, fg, Category.id_comp, Category.comp_id]
  exact ⟨y.fiber, ⟨f, g, fg, gf⟩, rfl⟩

variable (K : D ⥤ C) (t : F ⟶ G)
    (s : K.toPseudofunctor.comp F ⟶ K.toPseudofunctor.comp G)
local notation "M" => Pseudofunctor.Grothendieck.map
local notation "P" => Pseudofunctor.Grothendieck.forget
local notation "R" => grothendieckPrecomp K

/-- In the labelled square over a point action a pair of compatible arrows
has a unique lift. The new label comes from the point and the fibre arrow
from the original action. -/
theorem labelledPrecomp_hom [(P (K.toPseudofunctor.comp G)).Faithful]
    (i : R F ⋙ M t ≅ M s ⋙ R G) (hi : ∀ z, (i.hom.app z).base = 𝟙 (K.obj z.base))
    {x y : (K.toPseudofunctor.comp F).Grothendieck}
    (n : (R F).obj x ⟶ (R F).obj y) (g : (M s).obj x ⟶ (M s).obj y)
    (hn : (M t).map n ≫ i.hom.app y = i.hom.app x ≫ (R G).map g) :
    ∃! m : x ⟶ y, (R F).map m = n ∧ (M s).map m = g := by
  have h := congrArg (P G).map hn
  change n.base ≫ (i.hom.app y).base = (i.hom.app x).base ≫ K.map g.base at h
  erw [hi, hi, Category.comp_id, Category.id_comp] at h
  rcases n with ⟨b, v⟩
  change b = K.map g.base at h
  subst b
  refine ⟨⟨g.base, v⟩, ⟨rfl, (P (K.toPseudofunctor.comp G)).map_injective rfl⟩, ?_⟩
  rintro ⟨a, w⟩ ⟨he, hg⟩
  have ha : a = g.base := congrArg (P (K.toPseudofunctor.comp G)).map hg
  subst a
  exact congrArg (fun z => (⟨g.base, z⟩ : x ⟶ y)) (eq_of_heq
    (Pseudofunctor.Grothendieck.Hom.mk.inj he).2)

/-- Every compatible pair of labelled objects is obtained by transporting
the action object along its given comparison of labels. -/
theorem labelledPrecomp_obj [(P G).Faithful] [(P (K.toPseudofunctor.comp G)).Full]
    [(P (K.toPseudofunctor.comp G)).Faithful] (hF : ∀ c, IsGroupoid (F.obj ⟨c⟩))
    (i : R F ⋙ M t ≅ M s ⋙ R G) (hi : ∀ z, (i.hom.app z).base = 𝟙 (K.obj z.base))
    (x : F.Grothendieck) (y : (K.toPseudofunctor.comp G).Grothendieck)
    (e : (M t).obj x ≅ (R G).obj y) :
    ∃ (z : (K.toPseudofunctor.comp F).Grothendieck) (a : x ≅ (R F).obj z)
      (b : y ≅ (M s).obj z), (M t).map a.hom ≫ i.hom.app z = e.hom ≫ (R G).map b.hom := by
  obtain ⟨w, a, ha⟩ := labelledPrecomp_iso hF x ((P G).mapIso e)
  let z : (K.toPseudofunctor.comp F).Grothendieck := ⟨y.base, w⟩
  let p := P (K.toPseudofunctor.comp G)
  let b : y ≅ (M s).obj z := p.preimageIso (Iso.refl y.base)
  have hb : b.hom.base = 𝟙 y.base := p.map_preimage _
  refine ⟨z, a, b, (P G).map_injective ?_⟩
  change a.hom.base ≫ (i.hom.app z).base = e.hom.base ≫ K.map b.hom.base
  erw [ha, hi, hb, K.map_id, Category.comp_id]
end HodgeAtoms.Stack
