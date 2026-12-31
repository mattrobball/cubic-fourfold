module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.evaluate
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
public import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.fixed_labels_action.api
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.loop_model_diagram
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.loop_transport
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.extract_loops
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.from_loops
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.vertical_extension
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.stage_loops

/-!
# An object isomorphic to its translates is fixed
-/

public section

open CategoryTheory Opposite
open scoped Bicategory

universe u v w z r

namespace HodgeAtoms

/-- Let a group presheaf `G` act on `F` and let `ρ : H ⟶ G`. Let `W` be universal among objects over `U`
with a section `g` of `H`, and suppose that over every object the unit section of such a universal
object detects equality of morphisms of `F`. If the pullback to `W` of an object `x` over `U` has an
arrow to itself over the label `g`, then `x` is isomorphic to the value of a homotopy fixed object. -/
theorem HomotopyFixedFiber.essImage_of_universal_loop {C : Type u} [Category.{v} C]
    {G H : Cᵒᵖ ⥤ GrpCat.{r}} (ρ : H ⟶ G) {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    (A : CoherentGroupPresheafAction G F) (hF : ∀ V : Cᵒᵖ, IsGroupoid (F.obj ⟨V⟩))
    {U W : C} (π : W ⟶ U) (e : U ⟶ W) (he : e ≫ π = 𝟙 U) (g : H.obj (op W))
    (hg : (H.map e.op).hom g = 1)
    (univ : ∀ (V : C) (f : V ⟶ U) (k : H.obj (op V)),
      ∃! t : V ⟶ W, t ≫ π = f ∧ (H.map t.op).hom g = k)
    (rigid : ∀ V : C, ∃ (W' : C) (π' : W' ⟶ V) (e' : V ⟶ W') (g' : H.obj (op W')),
      e' ≫ π' = 𝟙 V ∧ (H.map e'.op).hom g' = 1 ∧
      (∀ k : H.obj (op V), ∃ t : V ⟶ W', t ≫ π' = 𝟙 V ∧ (H.map t.op).hom g' = k) ∧
      (F.map e'.op.toLoc).toFunctor.Faithful)
    (x : F.obj ⟨op U⟩)
    (n : (actionFiberInclusion A W).obj ((F.map π.op.toLoc).toFunctor.obj x) ⟶
      (actionFiberInclusion A W).obj ((F.map π.op.toLoc).toFunctor.obj x))
    (hn : n.base = eqToHom (actionFiberInclusion_obj_base A W _) ≫
      Stack.singleObjSectionLabel (P := G) (op W) ((ρ.app (op W)).hom g) ≫
        eqToHom (actionFiberInclusion_obj_base A W _).symm) :
    (HomotopyFixedFiber.evaluateToFiber ρ A U).essImage x := by
  have hgr : ∀ q, IsGroupoid (A.action.obj q) := fun q => action_fiber_isGroupoid A hF q.as
  obtain ⟨Z, hZobj, hbase⟩ := actionFiberInclusion_restrictionDiagram hF A x (Over.forget U)
    (fun D => D.hom) (fun _ _ f => Over.w f)
  let Q := G.singleObjSection.toFunctor
  have hb : ∀ a : (Over U)ᵒᵖ, (Z.obj a).base = Q.obj (op a.unop.left) :=
    fun a => Functor.congr_obj hbase a
  let label (a : (Over U)ᵒᵖ) (s : H.obj (op a.unop.left)) : (Z.obj a).base ⟶ (Z.obj a).base :=
    eqToHom (hb a) ≫ Stack.singleObjSectionLabel (P := G) (op a.unop.left)
      ((ρ.app (op a.unop.left)).hom s) ≫ eqToHom (hb a).symm
  have hZmap : ∀ {a b : (Over U)ᵒᵖ} (h : a ⟶ b), (Z.map h).base =
      eqToHom (hb a) ≫ Q.map h.unop.left.op ≫ eqToHom (hb b).symm :=
    fun h => Functor.congr_hom hbase h
  -- the labels are multiplicative and natural
  have lone : ∀ a, label a 1 = 𝟙 _ := by
    intro a
    dsimp only [label]
    rw [map_one, Stack.singleObjSectionLabel_one, Category.id_comp, eqToHom_trans, eqToHom_refl]
  have lmul : ∀ a s t, label a s ≫ label a t = label a (t * s) := by
    intro a s t
    dsimp only [label]
    rw [map_mul, ← Stack.singleObjSectionLabel_comp]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have lnat : ∀ {a b : (Over U)ᵒᵖ} (h : a ⟶ b) (s : H.obj (op a.unop.left)),
      label a s ≫ (Z.map h).base = (Z.map h).base ≫ label b ((H.map h.unop.left.op).hom s) := by
    intro a b h s
    have h1 : Stack.singleObjSectionLabel (P := G) (op a.unop.left)
          ((ρ.app (op a.unop.left)).hom s) ≫ Q.map h.unop.left.op =
        Q.map h.unop.left.op ≫ Stack.singleObjSectionLabel (P := G) (op b.unop.left)
          ((ρ.app (op b.unop.left)).hom ((H.map h.unop.left.op).hom s)) := by
      refine (Stack.singleObjSectionLabel_naturality (P := G) h.unop.left.op _).trans ?_
      exact congrArg (fun k => Q.map h.unop.left.op ≫
        Stack.singleObjSectionLabel (P := G) (op b.unop.left) k)
        (ConcreteCategory.congr_hom (ρ.naturality h.unop.left.op) s).symm
    rw [hZmap h]
    dsimp only [label]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (Stack.singleObjSectionLabel (P := G) _ _), h1, Category.assoc]
  let o : Over U := Over.mk (𝟙 U)
  let q : Over U := Over.mk π
  let ē : o ⟶ q := Over.homMk e he
  let p : q ⟶ o := Over.homMk π (Category.comp_id π)
  have hep : ē ≫ p = 𝟙 o := Over.OverMorphism.ext he
  -- the given arrow, on the diagram
  have hn' : ∃ n' : Z.obj (op q) ⟶ Z.obj (op q), n'.base = label (op q) g := by
    have move : ∀ {c c' : A.action.Grothendieck} (h : c = c')
        {b : Grothendieck (deloopedPresheaf G)} (h₁ : c.base = b) (h₂ : c'.base = b) (l : b ⟶ b)
        (n : c' ⟶ c'), n.base = eqToHom h₂ ≫ l ≫ eqToHom h₂.symm →
        ∃ n' : c ⟶ c, n'.base = eqToHom h₁ ≫ l ≫ eqToHom h₁.symm := by
      rintro c _ rfl b h₁ h₂ l n hn
      exact ⟨n, hn⟩
    exact move (hZobj q) (hb (op q)) (actionFiberInclusion_obj_base A W _) _ n hn
  obtain ⟨n', hn'⟩ := hn'
  -- normalize it at the unit
  have hm₁ : ∃ m₁ : Z.obj (op q) ⟶ Z.obj (op q), m₁.base = label (op q) g ∧
      m₁ ≫ Z.map ē.op = Z.map ē.op := by
    obtain ⟨v, ⟨hv, hv'⟩, -⟩ := Stack.groth_existsUnique_factor (n' ≫ Z.map ē.op) (Z.map ē.op)
      (𝟙 _) (by
        refine (Category.comp_id _).trans ?_
        change n'.base ≫ (Z.map ē.op).base = _
        rw [hn', lnat ē.op g]
        refine (congrArg (fun k => (Z.map ē.op).base ≫ label (op o) k) hg).trans ?_
        rw [lone]
        exact Category.comp_id _)
    obtain ⟨c, ⟨hc, hc'⟩, -⟩ := Stack.groth_existsUnique_factor (Z.map p.op) (v ≫ Z.map p.op)
      (𝟙 _) (by
        refine (Category.comp_id _).trans ?_
        change _ = v.base ≫ (Z.map p.op).base
        rw [hv, Category.id_comp])
    have hdr : Z.map p.op ≫ Z.map ē.op = 𝟙 _ := by
      rw [← Z.map_comp, ← op_comp, hep, op_id, Z.map_id]
    have hcr : c ≫ Z.map ē.op = Z.map ē.op ≫ v := by
      refine groth_cancel (Z.map p.op) _ _ ?_ ?_
      · change c.base ≫ (Z.map ē.op).base = (Z.map ē.op).base ≫ v.base
        rw [hc, hv, Category.id_comp, Category.comp_id]
      · rw [← Category.assoc, hc', Category.assoc, hdr, Category.comp_id, ← Category.assoc, hdr,
          Category.id_comp]
    refine ⟨n' ≫ c, ?_, ?_⟩
    · change n'.base ≫ c.base = _
      rw [hc, hn', Category.comp_id]
    · rw [Category.assoc, hcr, ← Category.assoc, hv']
  obtain ⟨m₁, hm₁b, hm₁e⟩ := hm₁
  -- the loops, by pullback from the universal one
  have huni : ∀ (a : (Over U)ᵒᵖ) (s : H.obj (op a.unop.left)),
      ∃ t : a.unop ⟶ q, (H.map t.left.op).hom g = s ∧
        ∀ t' : a.unop ⟶ q, (H.map t'.left.op).hom g = s → t' = t := by
    intro a s
    obtain ⟨t, ⟨ht, hts⟩, hu⟩ := univ _ a.unop.hom s
    exact ⟨Over.homMk t ht, hts, fun t' ht' => Over.OverMorphism.ext (hu t'.left ⟨Over.w t', ht'⟩)⟩
  choose τ hτ hτu using huni
  have hex : ∀ (a : (Over U)ᵒᵖ) (s : H.obj (op a.unop.left)),
      ∃! m : Z.obj a ⟶ Z.obj a, m.base = label a s ∧
        Z.map (τ a s).op ≫ m = m₁ ≫ Z.map (τ a s).op := by
    intro a s
    refine Stack.groth_existsUnique_factor (Z.map (τ a s).op) _ _ ?_
    change _ = m₁.base ≫ (Z.map (τ a s).op).base
    rw [hm₁b, lnat (τ a s).op g]
    exact congrArg (fun k => (Z.map (τ a s).op).base ≫ label a k) (hτ a s).symm
  choose m hm _ using hex
  have hmb : ∀ a s, (m a s).base = label a s := fun a s => (hm a s).1
  have hmt : ∀ (a : (Over U)ᵒᵖ) (s : H.obj (op a.unop.left)) (t : a.unop ⟶ q),
      (H.map t.left.op).hom g = s → Z.map t.op ≫ m a s = m₁ ≫ Z.map t.op := by
    intro a s t ht
    rw [hτu a s t ht]
    exact (hm a s).2
  have hone : ∀ a, m a 1 = 𝟙 _ := by
    intro a
    let k : a.unop ⟶ o := Over.homMk a.unop.hom (Category.comp_id _)
    have h1 : (H.map (k ≫ ē).left.op).hom g = 1 := by
      change (H.map (k.left ≫ e).op).hom g = 1
      rw [op_comp, H.map_comp]
      exact (congrArg (H.map k.left.op).hom hg).trans (map_one _)
    have h2 : Z.map (k ≫ ē).op = Z.map ē.op ≫ Z.map k.op := by rw [op_comp, Z.map_comp]
    refine groth_cancel (Z.map (k ≫ ē).op) _ _ ((hmb a 1).trans (lone a)) ?_
    rw [hmt a 1 (k ≫ ē) h1, h2, ← Category.assoc, hm₁e]
    exact (Category.comp_id _).symm
  have hnat : ∀ ⦃a b : (Over U)ᵒᵖ⦄ (h : a ⟶ b) (s : H.obj (op a.unop.left)),
      m a s ≫ Z.map h = Z.map h ≫ m b ((H.map h.unop.left.op).hom s) := by
    intro a b h s
    refine groth_cancel (Z.map (τ a s).op) _ _ ?_ ?_
    · change (m a s).base ≫ (Z.map h).base = (Z.map h).base ≫ (m b _).base
      rw [hmb, hmb, lnat h s]
    · have h1 : (H.map (h.unop ≫ τ a s).left.op).hom g = (H.map h.unop.left.op).hom s := by
        change (H.map (h.unop.left ≫ (τ a s).left).op).hom g = _
        rw [op_comp, H.map_comp]
        exact congrArg (H.map h.unop.left.op).hom (hτ a s)
      have h2 : Z.map (h.unop ≫ τ a s).op = Z.map (τ a s).op ≫ Z.map h := by
        rw [op_comp, Z.map_comp]
        rfl
      rw [← Category.assoc, (hm a s).2, Category.assoc, ← h2, ← hmt b _ _ h1, h2, Category.assoc]
  have hmul : ∀ a s t, m a s ≫ m a t = m a (t * s) := by
    intro a s t
    obtain ⟨W', π', e', g', he', hg', huniv', hfaith⟩ := rigid a.unop.left
    let q' : Over U := Over.mk (π' ≫ a.unop.hom)
    let p' : q' ⟶ a.unop := Over.homMk π'
    let e₁ : a.unop ⟶ q' := Over.homMk e' (by
      change e' ≫ π' ≫ a.unop.hom = a.unop.hom
      rw [← Category.assoc, he', Category.id_comp])
    let s' : H.obj (op q'.left) := (H.map π'.op).hom s
    let g'' : H.obj (op q'.left) := g'
    have hs' : ∀ k : a.unop.left ⟶ W', k ≫ π' = 𝟙 _ → (H.map k.op).hom s' = s := by
      intro k hk
      change (H.map π'.op ≫ H.map k.op).hom s = s
      rw [← H.map_comp, ← op_comp, hk, op_id, H.map_id]
      rfl
    have hbb : ∀ (b : (Over U)ᵒᵖ) (s t : H.obj (op b.unop.left)),
        (m b s ≫ m b t).base = (m b (t * s)).base := by
      intro b s t
      change (m b s).base ≫ (m b t).base = _
      rw [hmb, hmb, hmb, lmul]
    have key : m (op q') s' ≫ m (op q') g'' = m (op q') (g'' * s') := by
      refine Stack.groth_cancel_faithful (Z.map e₁.op) ?_ _ _ (hbb _ _ _) ?_
      · have ha : (A.action.map (Q.map e'.op).toLoc).toFunctor.Faithful := by
          rw [← A.restrict] at hfaith
          exact hfaith
        change (A.action.map ((Z ⋙ Pseudofunctor.Grothendieck.forget A.action).map
          e₁.op).toLoc).toFunctor.Faithful
        rw [hbase]
        exact ha
      · rw [Category.assoc, hnat e₁.op g'', hnat e₁.op (g'' * s')]
        have h1 : (H.map e₁.op.unop.left.op).hom g'' = 1 := hg'
        have h2 : (H.map e₁.op.unop.left.op).hom (g'' * s') = s := by
          rw [map_mul, h1, one_mul]
          exact hs' e' he'
        have h3 : (H.map e₁.op.unop.left.op).hom s' = s := hs' e' he'
        rw [h1, h2, hone, Category.comp_id, hnat e₁.op s', h3]
    obtain ⟨t', ht', htg⟩ := huniv' t
    let t₁ : a.unop ⟶ q' := Over.homMk t' (by
      change t' ≫ π' ≫ a.unop.hom = a.unop.hom
      rw [← Category.assoc, ht', Category.id_comp])
    have h1 : m (op q') s' ≫ Z.map t₁.op = Z.map t₁.op ≫ m a s := by
      rw [hnat t₁.op s']
      exact congrArg (fun k => Z.map t₁.op ≫ m a k) (hs' t' ht')
    have h2 : m (op q') g'' ≫ Z.map t₁.op = Z.map t₁.op ≫ m a t := by
      rw [hnat t₁.op g'']
      exact congrArg (fun k => Z.map t₁.op ≫ m a k) htg
    have h3 : m (op q') (g'' * s') ≫ Z.map t₁.op = Z.map t₁.op ≫ m a (t * s) := by
      rw [hnat t₁.op (g'' * s')]
      refine congrArg (fun k => Z.map t₁.op ≫ m a k) ((map_mul _ _ _).trans ?_)
      exact congrArg₂ (· * ·) htg (hs' t' ht')
    refine groth_cancel (Z.map t₁.op) _ _ (hbb a s t) ?_
    rw [← h3, ← key, Category.assoc, h2]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ m a t) h1.symm).trans (Category.assoc _ _ _))
  obtain ⟨y, hy⟩ := HomotopyFixedFiber.exists_of_loops ρ A U Z m hone hmul hnat
    (fun a => (hb a.base).trans (fixedLabelsToAction_obj ρ U a).symm) (by
      intro a b h
      refine (congrArg ((Z.map h.base).base ≫ ·) (hmb b.base h.fiber)).trans ?_
      rw [hZmap, fixedLabelsToAction_map]
      dsimp only [label]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
      rfl)
  have h1 : (HomotopyFixedFiber.evaluateToFiber ρ A U).obj y =
      (F.map (𝟙 U).op.toLoc).toFunctor.obj x := by
    apply actionFiberInclusion_obj_injective A U
    refine (Functor.congr_obj (HomotopyFixedFiber.evaluateToFiber_spec ρ A U) y).trans (hy.trans ?_)
    rw [fixedLabelIdentity_base]
    exact hZobj o
  exact ⟨y, ⟨eqToIso h1 ≪≫ (Cat.Hom.toNatIso (F.mapId ⟨op U⟩)).app x⟩⟩

end HodgeAtoms
