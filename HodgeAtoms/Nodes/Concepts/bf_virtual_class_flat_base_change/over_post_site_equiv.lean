module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.sliceQuotientObjects
import HodgeAtoms.Nodes.Concepts.bf_cone_points_surjective_over_base.total_category_lifts

public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits Opposite
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a morphism `g : X' ⟶ X` of stacks in groupoids and an object `U'` in the total category of
`X'`, the induced functor `Over.post (map g) : Over U' ⥤ Over ((map g).obj U')` is an equivalence
of categories. -/
theorem overPost_map_isEquivalence {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (U' : X'.toSchPseudofunctor.CoGrothendieck) :
    (Over.post (map g) (X := U')).IsEquivalence := by
  let mp := map g
  let Φ : Over U' ⥤ Over (mp.obj U') := Over.post mp (X := U')
  have unique_over : ∀ {Y : StackInGroupoids.{u}}
      {w₁ w₂ w₃ : Y.toSchPseudofunctor.CoGrothendieck}
      (b₁ b₂ : w₁ ⟶ w₂) (h : w₂ ⟶ w₃),
      b₁.base = b₂.base → b₁ ≫ h = b₂ ≫ h → b₁ = b₂ := by
    intro Y w₁ w₂ w₃ b₁ b₂ h hbase hcomp
    cases b₁ with
    | mk f₁ φ₁ =>
      cases b₂ with
      | mk f₂ φ₂ =>
        dsimp only at hbase
        subst hbase
        refine Hom.ext _ _ rfl ?_
        have hfib := eq_of_heq (Hom.mk.inj hcomp).2
        dsimp only at hfib
        let := Y.isGroupoid w₁.base
        have h1 : φ₁ ≫ (Y.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map h.fiber =
            φ₂ ≫ (Y.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.map h.fiber :=
          (cancel_mono ((Y.toSchPseudofunctor.mapComp h.base.op.toLoc f₁.op.toLoc).inv.toNatTrans.app
            w₃.fiber)).mp (by simpa only [Category.assoc] using hfib)
        rw [eqToHom_refl, Category.comp_id]
        exact (cancel_mono _).mp h1
  have : Φ.Faithful :=
    { map_injective := fun {W₁ W₂} {α β} h => by
        apply Over.OverMorphism.ext
        have hbase : α.left.base = β.left.base :=
          congrArg (fun m : Φ.obj W₁ ⟶ Φ.obj W₂ => m.left.base) h
        exact unique_over α.left β.left W₂.hom hbase ((Over.w α).trans (Over.w β).symm) }
  have : Φ.Full :=
    { map_surjective := fun {W₁ W₂} φ => by
        have hbase : φ.left.base ≫ W₂.hom.base = W₁.hom.base :=
          congrArg Hom.base (Over.w φ)
        obtain ⟨b, hb_base, hb_comp⟩ := totalCategory_exists_lift
          (fun S => X'.isGroupoid S.unop) W₁.hom W₂.hom φ.left.base hbase
        refine ⟨Over.homMk b hb_comp, ?_⟩
        apply Over.OverMorphism.ext
        exact unique_over (mp.map b) φ.left (mp.map W₂.hom) hb_base
          ((mp.map_comp b W₂.hom).symm.trans ((congrArg mp.map hb_comp).trans (Over.w φ).symm)) }
  have : Φ.EssSurj :=
    { mem_essImage := fun V => by
        let wObj : X'.toSchPseudofunctor.CoGrothendieck :=
          ⟨V.left.base, (X'.toSchPseudofunctor.map V.hom.base.op.toLoc).toFunctor.obj U'.fiber⟩
        let w : wObj ⟶ U' := ⟨V.hom.base, 𝟙 _⟩
        obtain ⟨a, ha_base, ha_comp⟩ := totalCategory_exists_lift
          (fun S => X.isGroupoid S.unop) (mp.map w) V.hom (𝟙 V.left.base)
          (Category.id_comp V.hom.base)
        have ha_iso : IsIso a := totalCategory_isIso_of_isIso_base
          (fun S => X.isGroupoid S.unop) a (by rw [ha_base]; exact IsIso.id _)
        refine ⟨Over.mk w, ⟨Over.isoMk (asIso a) ha_comp⟩⟩ }
  exact {}

/-- The equivalence `Over.post (map g) : Over U' ⥤ Over ((map g).obj U')` identifies covering
sieves for the over-fppf topologies on `X'` and `X`. -/
theorem overPost_mem_over_iff {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (U' : X'.toSchPseudofunctor.CoGrothendieck)
    (W : Over U') (S : Sieve ((Over.post (map g) (X := U')).obj W)) :
    S ∈ (((forget X.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology).over
        ((map g).obj U')) ((Over.post (map g) (X := U')).obj W) ↔
      S.functorPullback (Over.post (map g) (X := U')) ∈
        (((forget X'.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology).over U') W := by
  let mp := map g
  let Φ : Over U' ⥤ Over (mp.obj U') := Over.post mp (X := U')
  have : Φ.IsEquivalence := overPost_map_isEquivalence g U'
  have hSieveEq :
      (Sieve.overEquiv W (S.functorPullback Φ)).functorPushforward (forget X'.toSchPseudofunctor) =
        (Sieve.overEquiv (Φ.obj W) S).functorPushforward (forget X.toSchPseudofunctor) := by
    apply le_antisymm
    · rintro T f ⟨u, a, c, ha, rfl⟩
      obtain ⟨V', b', k', hb', hk'⟩ := ha
      refine ⟨mp.obj u, mp.map a, c, ?_, rfl⟩
      exact ⟨Φ.obj V', Φ.map b', mp.map k', hb',
        (congrArg mp.map hk').trans (mp.map_comp k' b'.left)⟩
    · rintro T f ⟨u, a, c, ha, rfl⟩
      obtain ⟨V, b, k, hb, hk⟩ := ha
      let V' : Over U' := Φ.objPreimage V
      let eV : Φ.obj V' ≅ V := Φ.objObjPreimageIso V
      let b' : V' ⟶ W := Φ.preimage (eV.hom ≫ b)
      have hb' : (S.functorPullback Φ).arrows b' := by
        change S.arrows (Φ.map b')
        rw [Φ.map_preimage]
        exact S.downward_closed hb eV.hom
      have hu_base : eV.inv.left.base ≫ b'.left.base = b.left.base := by
        have h1 : eV.inv.left ≫ (Φ.map b').left = b.left := by
          have := congrArg Over.Hom.left (Φ.map_preimage (eV.hom ≫ b))
          dsimp only [Over.comp_left] at this
          rw [this, ← Category.assoc, show eV.inv.left ≫ eV.hom.left = 𝟙 V.left from
            congrArg Over.Hom.left eV.inv_hom_id, Category.id_comp]
        exact congrArg Hom.base h1
      have hkb : a.base = k.base ≫ b.left.base := congrArg Hom.base hk
      refine ⟨V'.left, b'.left, c ≫ k.base ≫ eV.inv.left.base, ?_, ?_⟩
      · exact ⟨V', b', 𝟙 V'.left, hb', (Category.id_comp _).symm⟩
      · change c ≫ a.base = (c ≫ k.base ≫ eV.inv.left.base) ≫ b'.left.base
        rw [Category.assoc, Category.assoc, hu_base, hkb]
  constructor
  · intro hS
    rw [GrothendieckTopology.mem_over_iff] at hS ⊢
    apply Functor.mem_restrictedTopology_of_functorPushforward_mem
    rw [hSieveEq]
    exact totalCategory_functorPushforward_mem (fun S => X.isGroupoid S.unop)
      Scheme.fppfTopology hS
  · intro hS'
    rw [GrothendieckTopology.mem_over_iff] at hS' ⊢
    apply Functor.mem_restrictedTopology_of_functorPushforward_mem
    rw [← hSieveEq]
    exact totalCategory_functorPushforward_mem (fun S => X'.isGroupoid S.unop)
      Scheme.fppfTopology hS'

/-- Precomposing a `Type u`-valued sheaf with an equivalence of categories whose forward functor
pushes covering sieves to covering sieves yields a sheaf. -/
theorem isSheaf_comp_equiv {𝒞 𝒟 : Type (u+1)} [Category.{u} 𝒞] [Category.{u} 𝒟]
    {J₁ : GrothendieckTopology 𝒞} {J₂ : GrothendieckTopology 𝒟}
    (eqv : 𝒞 ≌ 𝒟)
    (hcov : ∀ {U : 𝒞} {S : Sieve U},
      S ∈ J₁ U → S.functorPushforward eqv.functor ∈ J₂ (eqv.functor.obj U))
    (G : Sheaf J₂ (Type u)) :
    Presheaf.IsSheaf J₁ (eqv.functor.op ⋙ G.obj) := by
  classical
  have map_comp_pt : ∀ {a b c : 𝒟ᵒᵖ} (f₁ : a ⟶ b) (f₂ : b ⟶ c) (x : G.obj.obj a),
      G.obj.map f₂ (G.obj.map f₁ x) = G.obj.map (f₁ ≫ f₂) x := by
    intro a b c f₁ f₂ x
    rw [G.obj.map_comp]
    rfl
  have map_id_pt : ∀ (a : 𝒟ᵒᵖ) (x : G.obj.obj a), G.obj.map (𝟙 a) x = x := by
    intro a x
    rw [G.obj.map_id]
    rfl
  rw [isSheaf_iff_isSheaf_of_type]
  intro U S hS x hx
  let S' : Sieve (eqv.functor.obj U) := S.functorPushforward eqv.functor
  have hS' : S' ∈ J₂ (eqv.functor.obj U) := hcov hS
  have hG : Presieve.IsSheafFor G.obj S'.arrows :=
    (isSheaf_iff_isSheaf_of_type J₂ G.obj).mp G.property S' hS'
  let x' : Presieve.FamilyOfElements G.obj S'.arrows := fun {V} f hf =>
    G.obj.map hf.choose_spec.choose_spec.choose.op
      (x hf.choose_spec.choose hf.choose_spec.choose_spec.choose_spec.1)
  have hx'_eval : ∀ {V : 𝒟} {W : 𝒞} (g₁ : W ⟶ U) (hg₁ : S.arrows g₁) (c : V ⟶ eqv.functor.obj W)
      (f : V ⟶ eqv.functor.obj U) (_ : c ≫ eqv.functor.map g₁ = f) (hf : S'.arrows f),
      x' f hf = G.obj.map c.op (x g₁ hg₁) := by
    intro V W g₁ hg₁ c f hfc hf
    let W₀ := hf.choose
    let g₀ := hf.choose_spec.choose
    let c₀ := hf.choose_spec.choose_spec.choose
    let hg₀ : S.arrows g₀ := hf.choose_spec.choose_spec.choose_spec.1
    have hfc₀ : c₀ ≫ eqv.functor.map g₀ = f := hf.choose_spec.choose_spec.choose_spec.2.symm
    let V' : 𝒞 := eqv.inverse.obj V
    let k : V' ⟶ W := eqv.functor.preimage (eqv.counitIso.hom.app V ≫ c)
    let k₀ : V' ⟶ W₀ := eqv.functor.preimage (eqv.counitIso.hom.app V ≫ c₀)
    have hkg : k ≫ g₁ = k₀ ≫ g₀ := eqv.functor.map_injective (by
      rw [eqv.functor.map_comp, eqv.functor.map_comp, eqv.functor.map_preimage,
        eqv.functor.map_preimage, Category.assoc, Category.assoc, hfc, hfc₀])
    have hcompat := hx k k₀ hg₁ hg₀ hkg
    have h1 : G.obj.map (eqv.counitIso.hom.app V).op (G.obj.map c.op (x g₁ hg₁)) =
        G.obj.map (eqv.functor.map k).op (x g₁ hg₁) := by
      refine (map_comp_pt c.op (eqv.counitIso.hom.app V).op (x g₁ hg₁)).trans ?_
      rw [← op_comp, eqv.functor.map_preimage]
      rfl
    have h2 : G.obj.map (eqv.counitIso.hom.app V).op (G.obj.map c₀.op (x g₀ hg₀)) =
        G.obj.map (eqv.functor.map k₀).op (x g₀ hg₀) := by
      refine (map_comp_pt c₀.op (eqv.counitIso.hom.app V).op (x g₀ hg₀)).trans ?_
      rw [← op_comp, eqv.functor.map_preimage]
      rfl
    have h3 : G.obj.map (eqv.counitIso.hom.app V).op (G.obj.map c₀.op (x g₀ hg₀)) =
        G.obj.map (eqv.counitIso.hom.app V).op (G.obj.map c.op (x g₁ hg₁)) :=
      h2.trans (hcompat.symm.trans h1.symm)
    have hinv := congrArg (G.obj.map (eqv.counitIso.inv.app V).op) h3
    have hcancel : ∀ t : G.obj.obj (op V),
        G.obj.map (eqv.counitIso.inv.app V).op (G.obj.map (eqv.counitIso.hom.app V).op t) = t := by
      intro t
      rw [map_comp_pt, ← op_comp, eqv.counitIso.inv_hom_id_app, op_id, map_id_pt]
    simpa only [x', hcancel] using hinv
  have hx' : x'.Compatible := by
    intro V₁ V₂ Z a₁ a₂ f₁ f₂ hf₁ hf₂ ha
    obtain ⟨W₁, g₁, c₁, hg₁, rfl⟩ := hf₁
    obtain ⟨W₂, g₂, c₂, hg₂, rfl⟩ := hf₂
    rw [hx'_eval g₁ hg₁ c₁ _ rfl, hx'_eval g₂ hg₂ c₂ _ rfl]
    have h1 : G.obj.map a₁.op (G.obj.map c₁.op (x g₁ hg₁)) =
        x' (a₁ ≫ c₁ ≫ eqv.functor.map g₁)
          ⟨W₁, g₁, a₁ ≫ c₁, hg₁, (Category.assoc _ _ _).symm⟩ := by
      rw [hx'_eval g₁ hg₁ (a₁ ≫ c₁) _ (Category.assoc _ _ _)]
      exact map_comp_pt c₁.op a₁.op (x g₁ hg₁)
    have h2 : G.obj.map a₂.op (G.obj.map c₂.op (x g₂ hg₂)) =
        x' (a₂ ≫ c₂ ≫ eqv.functor.map g₂)
          ⟨W₂, g₂, a₂ ≫ c₂, hg₂, (Category.assoc _ _ _).symm⟩ := by
      rw [hx'_eval g₂ hg₂ (a₂ ≫ c₂) _ (Category.assoc _ _ _)]
      exact map_comp_pt c₂.op a₂.op (x g₂ hg₂)
    rw [h1, h2]
    congr 1
  refine ⟨hG.amalgamate x' hx', fun {W} g₁ hg₁ => ?_, fun t ht => ?_⟩
  · have hmem : S'.arrows (eqv.functor.map g₁) := ⟨W, g₁, 𝟙 _, hg₁, (Category.id_comp _).symm⟩
    have hm := hG.isAmalgamation hx' (eqv.functor.map g₁) hmem
    rw [hx'_eval g₁ hg₁ (𝟙 _) (eqv.functor.map g₁) (Category.id_comp _) hmem, op_id,
      map_id_pt] at hm
    exact hm
  · apply hG.isSeparatedFor.ext
    intro V f hf
    obtain ⟨W, g₁, c, hg₁, rfl⟩ := hf
    rw [hG.isAmalgamation hx' _ ⟨W, g₁, c, hg₁, rfl⟩, hx'_eval g₁ hg₁ c _ rfl, ← ht g₁ hg₁]
    exact (map_comp_pt (eqv.functor.map g₁).op c.op t).symm

/-- Every quotient object over `U'` for the pulled-back two-term complex `[M₁'/M₀']` descends
along `Over.post (map g)` to a quotient object over `(map g).obj U'` for `[M₁/M₀]`. -/
theorem abelianQuotientStack_slicePullObj_essSurj {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X)
    (M₀ M₁ : StackFiniteLocallyFreeModule X) (δ : M₀.carrier ⟶ M₁.carrier)
    (U' : X'.toSchPseudofunctor.CoGrothendieck)
    (P' : sliceQuotientObjects
      ((forget X'.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology)
      ((SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X'.toSchPseudofunctor X'.isGroupoid))).obj
        (stackFiniteLocallyFree_pullback g M₀).carrier)
      ((SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X'.toSchPseudofunctor X'.isGroupoid))).obj
        (stackFiniteLocallyFree_pullback g M₁).carrier)
      ((SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X'.toSchPseudofunctor X'.isGroupoid))).map
        (stackFiniteLocallyFree_pullbackMap g δ))
      U') :
    let mp := map g
    let J := (forget X.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology
    let J' := (forget X'.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology
    let forgetMod := SheafOfModules.toSheaf
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid))
    let forgetMod' := SheafOfModules.toSheaf
      (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X'.toSchPseudofunctor X'.isGroupoid))
    let A₀ := forgetMod.obj M₀.carrier
    let A₁ := forgetMod.obj M₁.carrier
    let dAb : A₀ ⟶ A₁ := forgetMod.map δ
    let A₀' := forgetMod'.obj (stackFiniteLocallyFree_pullback g M₀).carrier
    ∃ (P : sliceQuotientObjects J A₀ A₁ dAb (mp.obj U'))
      (f : (Over.post mp (X := U')).op ⋙ P.torsor.sheaf.obj ⟶ P'.torsor.sheaf.obj),
      (∀ (W : (Over U')ᵒᵖ)
        (a : ((abelianSheafToGrpSheaf (J'.over U')).obj (A₀'.over U')).obj.obj W)
        (p : P.torsor.sheaf.obj.obj (op ((Over.post mp (X := U')).obj W.unop))),
        f.app W (@SMul.smul _ _
          (P.torsor.mulAction (op ((Over.post mp (X := U')).obj W.unop))).toSMul a p) =
          a • f.app W p) ∧
      (∀ (W : Over U') (p : P.torsor.sheaf.obj.obj (op ((Over.post mp (X := U')).obj W))),
        P'.toB W (f.app (op W) p) = P.toB ((Over.post mp (X := U')).obj W) p) := by
  classical
  let mp := map g
  let Φ : Over U' ⥤ Over (mp.obj U') := Over.post mp (X := U')
  have : Φ.IsEquivalence := overPost_map_isEquivalence g U'
  let e : Over U' ≌ Over (mp.obj U') := Φ.asEquivalence
  let J := (forget X.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology
  let J' := (forget X'.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology
  let forgetMod := SheafOfModules.toSheaf
    (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid))
  let forgetMod' := SheafOfModules.toSheaf
    (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf X'.toSchPseudofunctor X'.isGroupoid))
  let A₀ := forgetMod.obj M₀.carrier
  let A₁ := forgetMod.obj M₁.carrier
  let dAb : A₀ ⟶ A₁ := forgetMod.map δ
  let A₀' := forgetMod'.obj (stackFiniteLocallyFree_pullback g M₀).carrier
  let A₁' := forgetMod'.obj (stackFiniteLocallyFree_pullback g M₁).carrier
  let dAb' : A₀' ⟶ A₁' := forgetMod'.map (stackFiniteLocallyFree_pullbackMap g δ)
  have map_comp_pt : ∀ {a b c : (Over U')ᵒᵖ} (f₁ : a ⟶ b) (f₂ : b ⟶ c)
      (x : P'.torsor.sheaf.obj.obj a),
      P'.torsor.sheaf.obj.map f₂ (P'.torsor.sheaf.obj.map f₁ x) =
        P'.torsor.sheaf.obj.map (f₁ ≫ f₂) x := by
    intro a b c f₁ f₂ x
    rw [P'.torsor.sheaf.obj.map_comp]
    rfl
  have push_mem : ∀ {W : Over U'} {S : Sieve W},
      S ∈ (J'.over U') W → S.functorPushforward Φ ∈ (J.over (mp.obj U')) (Φ.obj W) := by
    intro W S hS
    rw [overPost_mem_over_iff g U' W]
    exact (J'.over U').superset_covering (fun Z f hf => ⟨Z, f, 𝟙 _, hf, (Category.id_comp _).symm⟩) hS
  have push_inv_mem : ∀ {V : Over (mp.obj U')} {S : Sieve V},
      S ∈ (J.over (mp.obj U')) V → S.functorPushforward e.inverse ∈ (J'.over U') (e.inverse.obj V) := by
    intro V S hS
    have h1 : S.pullback (e.counitIso.hom.app V) ∈
        (J.over (mp.obj U')) (Φ.obj (e.inverse.obj V)) :=
      (J.over (mp.obj U')).pullback_stable (e.counitIso.hom.app V) hS
    rw [overPost_mem_over_iff g U' (e.inverse.obj V)] at h1
    refine (J'.over U').superset_covering ?_ h1
    intro Z f hf
    have hmem : S.arrows (e.functor.map f ≫ e.counitIso.hom.app V) := hf
    refine ⟨e.functor.obj Z, e.functor.map f ≫ e.counitIso.hom.app V,
      e.unitIso.hom.app Z, hmem, ?_⟩
    rw [e.inverse.map_comp, ← Category.assoc]
    have hnat : e.unitIso.hom.app Z ≫ e.inverse.map (e.functor.map f) =
        f ≫ e.unitIso.hom.app (e.inverse.obj V) := (e.unitIso.hom.naturality f).symm
    have htri_inv_obj : e.unitIso.hom.app (e.inverse.obj V) ≫ e.inverse.map (e.counitIso.hom.app V) =
        𝟙 (e.inverse.obj V) := by
      apply e.functor.map_injective
      rw [e.functor.map_comp, e.functor.map_id (e.inverse.obj V)]
      have hnatc := e.counitIso.hom.naturality (e.counitIso.hom.app V)
      have h2 : e.functor.map (e.inverse.map (e.counitIso.hom.app V)) =
          e.counitIso.hom.app (e.functor.obj (e.inverse.obj V)) :=
        (cancel_mono (e.counitIso.hom.app V)).mp hnatc
      rw [h2]
      exact e.functor_unitIso_comp (e.inverse.obj V)
    rw [hnat, Category.assoc, htri_inv_obj, Category.comp_id]
  have hdAb'_app : ∀ (W : Over U') (a : (A₀'.over U').obj.obj (op W)),
      ((J'.overPullback AddCommGrpCat U').map dAb').hom.app (op W) a =
        ((J.overPullback AddCommGrpCat (mp.obj U')).map dAb).hom.app (op (Φ.obj W)) a := by
    intro W a
    change ((stackFiniteLocallyFree_pullbackMap g δ).val.app (op W.left)).hom a =
      (δ.val.app (op (mp.obj W.left))).hom a
    rw [stackFiniteLocallyFree_pullbackMap_val]
    rfl
  have htri : ∀ W : Over U', e.counitIso.hom.app (Φ.obj W) = Φ.map (e.unitIso.inv.app W) := by
    intro W
    have h : Φ.map (e.unitIso.hom.app W) ≫ e.counitIso.hom.app (Φ.obj W) = 𝟙 (Φ.obj W) :=
      e.functor_unitIso_comp W
    have h1 : Φ.map (e.unitIso.inv.app W) ≫ Φ.map (e.unitIso.hom.app W) =
        𝟙 (Φ.obj (e.inverse.obj (Φ.obj W))) := by
      rw [← Φ.map_comp, e.unitIso.inv_hom_id_app W, Φ.map_id]
      rfl
    calc e.counitIso.hom.app (Φ.obj W)
      _ = 𝟙 (Φ.obj (e.inverse.obj (Φ.obj W))) ≫ e.counitIso.hom.app (Φ.obj W) :=
          (Category.id_comp _).symm
      _ = (Φ.map (e.unitIso.inv.app W) ≫ Φ.map (e.unitIso.hom.app W)) ≫
            e.counitIso.hom.app (Φ.obj W) := by rw [← h1]
      _ = Φ.map (e.unitIso.inv.app W) ≫
            (Φ.map (e.unitIso.hom.app W) ≫ e.counitIso.hom.app (Φ.obj W)) := Category.assoc _ _ _
      _ = Φ.map (e.unitIso.inv.app W) :=
          (congrArg (Φ.map (e.unitIso.inv.app W) ≫ ·) h).trans (Category.comp_id _)
  have htri_inv : ∀ W : Over U', e.counitIso.inv.app (Φ.obj W) = Φ.map (e.unitIso.hom.app W) := by
    intro W
    have h1 : Φ.map (e.unitIso.inv.app W) ≫ Φ.map (e.unitIso.hom.app W) =
        𝟙 (Φ.obj (e.inverse.obj (Φ.obj W))) := by
      rw [← Φ.map_comp, e.unitIso.inv_hom_id_app W, Φ.map_id]
      rfl
    calc e.counitIso.inv.app (Φ.obj W)
      _ = e.counitIso.inv.app (Φ.obj W) ≫ 𝟙 (Φ.obj (e.inverse.obj (Φ.obj W))) :=
          (Category.comp_id _).symm
      _ = e.counitIso.inv.app (Φ.obj W) ≫
            (Φ.map (e.unitIso.inv.app W) ≫ Φ.map (e.unitIso.hom.app W)) := by rw [← h1]
      _ = (e.counitIso.inv.app (Φ.obj W) ≫ e.counitIso.hom.app (Φ.obj W)) ≫
            Φ.map (e.unitIso.hom.app W) := by rw [← Category.assoc, htri W]
      _ = Φ.map (e.unitIso.hom.app W) := by rw [e.counitIso.inv_hom_id_app, Category.id_comp]
  let G_grp := (abelianSheafToGrpSheaf (J.over (mp.obj U'))).obj (A₀.over (mp.obj U'))
  let G'_grp := (abelianSheafToGrpSheaf (J'.over U')).obj (A₀'.over U')
  let actHom (V : (Over (mp.obj U'))ᵒᵖ) :
      G_grp.obj.obj V →* G'_grp.obj.obj (op (e.inverse.obj V.unop)) :=
    (G_grp.obj.map (e.counitIso.hom.app V.unop).op).hom
  let act (V : (Over (mp.obj U'))ᵒᵖ) :
      MulAction (G_grp.obj.obj V) (P'.torsor.sheaf.obj.obj (op (e.inverse.obj V.unop))) :=
    MulAction.compHom _ (actHom V)
  let P : sliceQuotientObjects J A₀ A₁ dAb (mp.obj U') :=
    { torsor :=
        { sheaf := ⟨e.inverse.op ⋙ P'.torsor.sheaf.obj,
            isSheaf_comp_equiv e.symm push_inv_mem P'.torsor.sheaf⟩
          mulAction := act
          map_smul := fun {V₁ V₂} f a p => by
            let p' : P'.torsor.sheaf.obj.obj (op (e.inverse.obj V₁.unop)) := p
            change P'.torsor.sheaf.obj.map (e.inverse.map f.unop).op (actHom V₁ a • p') =
              actHom V₂ (G_grp.obj.map f a) • P'.torsor.sheaf.obj.map (e.inverse.map f.unop).op p'
            rw [P'.torsor.map_smul]
            congr 1
            change G_grp.obj.map (Φ.map (e.inverse.map f.unop)).op
              (G_grp.obj.map (e.counitIso.hom.app V₁.unop).op a) =
              G_grp.obj.map (e.counitIso.hom.app V₂.unop).op (G_grp.obj.map f a)
            have hc1 := ConcreteCategory.congr_hom
              (G_grp.obj.map_comp (e.counitIso.hom.app V₁.unop).op
                (Φ.map (e.inverse.map f.unop)).op) a
            have hc2 := ConcreteCategory.congr_hom
              (G_grp.obj.map_comp f (e.counitIso.hom.app V₂.unop).op) a
            have hnatG : (e.counitIso.hom.app V₁.unop).op ≫ (Φ.map (e.inverse.map f.unop)).op =
                f ≫ (e.counitIso.hom.app V₂.unop).op :=
              Quiver.Hom.unop_inj (e.counitIso.hom.naturality f.unop)
            exact hc1.symm.trans ((congrArg (fun u => G_grp.obj.map u a) hnatG).trans hc2)
          coversTop := fun V => by
            have hP' := P'.torsor.coversTop (e.inverse.obj V)
            have hPush := push_mem hP'
            have hPull := (J.over (mp.obj U')).pullback_stable (e.counitIso.inv.app V) hPush
            refine (J.over (mp.obj U')).superset_covering ?_ hPull
            intro Z f hf
            obtain ⟨W', b', c', hb', _⟩ := hf
            obtain ⟨⟨U_sec, ⟨pU⟩⟩, ⟨hWU⟩⟩ := hb'
            refine ⟨⟨Φ.obj U_sec, ⟨P'.torsor.sheaf.obj.map (e.unitIso.inv.app U_sec).op pU⟩⟩,
              ⟨c' ≫ Φ.map hWU⟩⟩
          bijective := fun V => by
            have hbijA : Function.Bijective (actHom V) :=
              ConcreteCategory.bijective_of_isIso (G_grp.obj.map (e.counitIso.hom.app V.unop).op)
            have hbijP := P'.torsor.bijective (op (e.inverse.obj V.unop))
            exact hbijP.comp (hbijA.prodMap Function.bijective_id) }
      toB := fun V p => (A₁.over (mp.obj U')).obj.map (e.counitIso.inv.app V).op
        (P'.toB (e.inverse.obj V) p)
      toB_natural := fun {V₁ V₂} f p => by
        change (A₁.over (mp.obj U')).obj.map f.op
          ((A₁.over (mp.obj U')).obj.map (e.counitIso.inv.app V₂).op
            (P'.toB (e.inverse.obj V₂) p)) =
          (A₁.over (mp.obj U')).obj.map (e.counitIso.inv.app V₁).op
            (P'.toB (e.inverse.obj V₁) (P'.torsor.sheaf.obj.map (e.inverse.map f).op p))
        rw [← P'.toB_natural (e.inverse.map f) p]
        change (A₁.over (mp.obj U')).obj.map f.op
          ((A₁.over (mp.obj U')).obj.map (e.counitIso.inv.app V₂).op _) =
          (A₁.over (mp.obj U')).obj.map (e.counitIso.inv.app V₁).op
            ((A₁.over (mp.obj U')).obj.map (Φ.map (e.inverse.map f)).op _)
        let b₂ : (A₁.over (mp.obj U')).obj.obj (op (Φ.obj (e.inverse.obj V₂))) :=
          P'.toB (e.inverse.obj V₂) p
        have hc1 := ConcreteCategory.congr_hom
          ((A₁.over (mp.obj U')).obj.map_comp (e.counitIso.inv.app V₂).op f.op) b₂
        have hc2 := ConcreteCategory.congr_hom
          ((A₁.over (mp.obj U')).obj.map_comp (Φ.map (e.inverse.map f)).op
            (e.counitIso.inv.app V₁).op) b₂
        have hnatA : (e.counitIso.inv.app V₂).op ≫ f.op =
            (Φ.map (e.inverse.map f)).op ≫ (e.counitIso.inv.app V₁).op :=
          Quiver.Hom.unop_inj (e.counitIso.inv.naturality f)
        exact hc1.symm.trans
          ((congrArg (fun u => (A₁.over (mp.obj U')).obj.map u b₂) hnatA).trans hc2)
      equivariant := fun V a p => by
        let p' : P'.torsor.sheaf.obj.obj (op (e.inverse.obj V)) := p
        let s₁ : (A₁.over (mp.obj U')).obj.obj (op V) :=
          ((J.overPullback AddCommGrpCat (mp.obj U')).map dAb).hom.app (op V) a
        let s₂ : (A₁.over (mp.obj U')).obj.obj (op V) :=
          (A₁.over (mp.obj U')).obj.map (e.counitIso.inv.app V).op (P'.toB (e.inverse.obj V) p')
        change (A₁.over (mp.obj U')).obj.map (e.counitIso.inv.app V).op
          (P'.toB (e.inverse.obj V) (actHom (op V)
            (abelianSheafToGrpSheafObjEquiv (A₀.over (mp.obj U')) (op V)
              (Multiplicative.ofAdd a)) • p')) = s₁ + s₂
        have hact : actHom (op V)
            (abelianSheafToGrpSheafObjEquiv (A₀.over (mp.obj U')) (op V) (Multiplicative.ofAdd a)) =
            abelianSheafToGrpSheafObjEquiv (A₀'.over U') (op (e.inverse.obj V))
              (Multiplicative.ofAdd ((A₀.over (mp.obj U')).obj.map (e.counitIso.hom.app V).op a)) :=
          rfl
        rw [hact]
        have heqP' := P'.equivariant (e.inverse.obj V)
          ((A₀.over (mp.obj U')).obj.map (e.counitIso.hom.app V).op a) p'
        rw [heqP', map_add]
        congr 1
        rw [hdAb'_app (e.inverse.obj V)]
        have hnatd := ConcreteCategory.congr_hom
          (((J.overPullback AddCommGrpCat (mp.obj U')).map dAb).hom.naturality
            (e.counitIso.hom.app V).op) a
        have hnatd' : ((J.overPullback AddCommGrpCat (mp.obj U')).map dAb).hom.app
            (op (Φ.obj (e.inverse.obj V)))
            ((A₀.over (mp.obj U')).obj.map (e.counitIso.hom.app V).op a) =
            (A₁.over (mp.obj U')).obj.map (e.counitIso.hom.app V).op s₁ :=
          hnatd
        rw [hnatd']
        have hc := ConcreteCategory.congr_hom
          ((A₁.over (mp.obj U')).obj.map_comp (e.counitIso.hom.app V).op
            (e.counitIso.inv.app V).op) s₁
        refine hc.symm.trans ?_
        rw [← op_comp, e.counitIso.inv_hom_id_app, op_id, CategoryTheory.Functor.map_id]
        rfl }
  let fNat : Φ.op ⋙ P.torsor.sheaf.obj ⟶ P'.torsor.sheaf.obj :=
    { app := fun W => P'.torsor.sheaf.obj.map (e.unitIso.hom.app W.unop).op
      naturality := fun {W₁ W₂} u => by
        ext p
        change P'.torsor.sheaf.obj.map (e.unitIso.hom.app W₂.unop).op
          (P'.torsor.sheaf.obj.map (e.inverse.map (Φ.map u.unop)).op p) =
          P'.torsor.sheaf.obj.map u
            (P'.torsor.sheaf.obj.map (e.unitIso.hom.app W₁.unop).op p)
        have hnatU : (e.inverse.map (Φ.map u.unop)).op ≫ (e.unitIso.hom.app W₂.unop).op =
            (e.unitIso.hom.app W₁.unop).op ≫ u :=
          Quiver.Hom.unop_inj (e.unitIso.hom.naturality u.unop).symm
        exact (map_comp_pt _ _ p).trans
          ((congrArg (fun v => P'.torsor.sheaf.obj.map v p) hnatU).trans
            (map_comp_pt _ _ p).symm) }
  refine ⟨P, fNat, ?_, ?_⟩
  · intro W a p
    let uW : W.unop ⟶ e.inverse.obj (Φ.obj W.unop) := e.unitIso.hom.app W.unop
    let p' : P'.torsor.sheaf.obj.obj (op (e.inverse.obj (Φ.obj W.unop))) := p
    let a' : G_grp.obj.obj (op (Φ.obj W.unop)) := a
    let q' : P'.torsor.sheaf.obj.obj W :=
      P'.torsor.sheaf.obj.map uW.op p'
    change P'.torsor.sheaf.obj.map uW.op (actHom (op (Φ.obj W.unop)) a' • p') = a • q'
    have hsm : P'.torsor.sheaf.obj.map uW.op (actHom (op (Φ.obj W.unop)) a' • p') =
        G'_grp.obj.map uW.op (actHom (op (Φ.obj W.unop)) a') • q' :=
      P'.torsor.map_smul uW.op (actHom (op (Φ.obj W.unop)) a') p'
    refine hsm.trans ?_
    congr 1
    change G_grp.obj.map (Φ.map uW).op
      (G_grp.obj.map (e.counitIso.hom.app (Φ.obj W.unop)).op a') = a'
    have hc := ConcreteCategory.congr_hom
      (G_grp.obj.map_comp (e.counitIso.hom.app (Φ.obj W.unop)).op (Φ.map uW).op) a'
    refine hc.symm.trans ?_
    have hfu : Φ.map uW ≫ e.counitIso.hom.app (Φ.obj W.unop) = 𝟙 (Φ.obj W.unop) :=
      e.functor_unitIso_comp W.unop
    rw [← op_comp, hfu, op_id]
    exact ConcreteCategory.congr_hom (G_grp.obj.map_id (op (Φ.obj W.unop))) a'
  · intro W p
    change P'.toB W (P'.torsor.sheaf.obj.map (e.unitIso.hom.app W).op p) =
      (A₁.over (mp.obj U')).obj.map (e.counitIso.inv.app (Φ.obj W)).op
        (P'.toB (e.inverse.obj (Φ.obj W)) p)
    have hnatB : (A₁'.over U').obj.map (e.unitIso.hom.app W).op
        (P'.toB (e.inverse.obj (Φ.obj W)) p) =
        P'.toB W (P'.torsor.sheaf.obj.map (e.unitIso.hom.app W).op p) :=
      P'.toB_natural (e.unitIso.hom.app W) p
    rw [← hnatB, htri_inv W]
    rfl

end HodgeAtoms.Stack
