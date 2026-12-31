module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_projection_ringed_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_ringed_upgrade
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
import Mathlib.CategoryTheory.Sites.LocallyBijective
import TauCeti.CategoryTheory.Comma.Presheaf.OverYoneda

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace HodgeAtoms.Stack

private def typePullbackEquiv {C' : Type*} [Category C'] (F : C' ⥤ Type w)
    {P A B C : C'} {f : A ⟶ C} {g : B ⟶ C}
    {fst : P ⟶ A} {snd : P ⟶ B} {hw : fst ≫ f = snd ≫ g}
    (hc : IsLimit (F.mapCone (PullbackCone.mk fst snd hw))) :
    F.obj P ≃ { q : F.obj A × F.obj B // F.map f q.1 = F.map g q.2 } where
  toFun u := ⟨(F.map fst u, F.map snd u), by
    have h1 : F.map fst ≫ F.map f = F.map snd ≫ F.map g := by
      rw [← F.map_comp, ← F.map_comp, hw]
    exact ConcreteCategory.congr_hom (CC := fun T : Type w => T) h1 u⟩
  invFun q :=
    (hc.lift
      { pt := PUnit.{w + 1}
        π :=
          { app := fun j => match j with
              | WalkingCospan.left => TypeCat.ofHom fun _ => q.1.1
              | WalkingCospan.right => TypeCat.ofHom fun _ => q.1.2
              | WalkingCospan.one => TypeCat.ofHom fun _ => F.map f q.1.1
            naturality := fun i j e => by
              cases e with
              | id _ => simp
              | term j0 =>
                cases j0 with
                | left => ext _; rfl
                | right => ext _; exact q.2 } }) PUnit.unit
  left_inv u := by
    let k₁ : PUnit.{w + 1} ⟶ F.obj P := TypeCat.ofHom fun _ => u
    let c' : Cone (cospan f g ⋙ F) :=
      { pt := PUnit.{w + 1}
        π :=
          { app := fun j => match j with
              | WalkingCospan.left => TypeCat.ofHom fun _ => F.map fst u
              | WalkingCospan.right => TypeCat.ofHom fun _ => F.map snd u
              | WalkingCospan.one => TypeCat.ofHom fun _ => F.map f (F.map fst u)
            naturality := fun i j e => by
              cases e with
              | id _ => simp
              | term j0 =>
                cases j0 with
                | left => ext _; rfl
                | right =>
                  ext _
                  have h1 : F.map fst ≫ F.map f = F.map snd ≫ F.map g := by
                    rw [← F.map_comp, ← F.map_comp, hw]
                  exact ConcreteCategory.congr_hom (CC := fun T : Type w => T) h1 u } }
    let k₂ : PUnit.{w + 1} ⟶ F.obj P := hc.lift c'
    have heq : k₂ = k₁ := hc.hom_ext fun j => by
      rcases j with _ | _ | _
      · rw [hc.fac c' WalkingCospan.one]
        ext _
        change F.map f (F.map fst u) = F.map (fst ≫ f) u
        rw [F.map_comp]; rfl
      · exact hc.fac c' WalkingCospan.left
      · exact hc.fac c' WalkingCospan.right
    exact ConcreteCategory.congr_hom (CC := fun T : Type w => T) heq PUnit.unit
  right_inv q := by
    let c' : Cone (cospan f g ⋙ F) :=
      { pt := PUnit.{w + 1}
        π :=
          { app := fun j => match j with
              | WalkingCospan.left => TypeCat.ofHom fun _ => q.1.1
              | WalkingCospan.right => TypeCat.ofHom fun _ => q.1.2
              | WalkingCospan.one => TypeCat.ofHom fun _ => F.map f q.1.1
            naturality := fun i j e => by
              cases e with
              | id _ => simp
              | term j0 =>
                cases j0 with
                | left => ext _; rfl
                | right => ext _; exact q.2 } }
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · exact ConcreteCategory.congr_hom (CC := fun T : Type w => T)
        (hc.fac c' WalkingCospan.left) PUnit.unit
    · exact ConcreteCategory.congr_hom (CC := fun T : Type w => T)
        (hc.fac c' WalkingCospan.right) PUnit.unit

private def typeProdEquiv {C' : Type*} [Category C'] (F : C' ⥤ Type w)
    {P A B : C'} {fst : P ⟶ A} {snd : P ⟶ B}
    (hc : IsLimit (F.mapCone (BinaryFan.mk fst snd))) :
    F.obj P ≃ F.obj A × F.obj B where
  toFun u := (F.map fst u, F.map snd u)
  invFun q :=
    (hc.lift
      { pt := PUnit.{w + 1}
        π :=
          { app := fun j => match j with
              | ⟨WalkingPair.left⟩ => TypeCat.ofHom fun _ => q.1
              | ⟨WalkingPair.right⟩ => TypeCat.ofHom fun _ => q.2
            naturality := fun i j e => by
              have : i = j := Discrete.ext (Discrete.eq_of_hom e)
              subst this
              have : e = 𝟙 i := Subsingleton.elim _ _
              subst this; simp } }) PUnit.unit
  left_inv u := by
    let k₁ : PUnit.{w + 1} ⟶ F.obj P := TypeCat.ofHom fun _ => u
    let c' : Cone (pair A B ⋙ F) :=
      { pt := PUnit.{w + 1}
        π :=
          { app := fun j => match j with
              | ⟨WalkingPair.left⟩ => TypeCat.ofHom fun _ => F.map fst u
              | ⟨WalkingPair.right⟩ => TypeCat.ofHom fun _ => F.map snd u
            naturality := fun i j e => by
              have : i = j := Discrete.ext (Discrete.eq_of_hom e)
              subst this
              have : e = 𝟙 i := Subsingleton.elim _ _
              subst this; simp } }
    let k₂ : PUnit.{w + 1} ⟶ F.obj P := hc.lift c'
    have heq : k₂ = k₁ := hc.hom_ext fun j => by
      rcases j with ⟨_ | _⟩
      · exact hc.fac c' ⟨WalkingPair.left⟩
      · exact hc.fac c' ⟨WalkingPair.right⟩
    exact ConcreteCategory.congr_hom (CC := fun T : Type w => T) heq PUnit.unit
  right_inv q := by
    let c' : Cone (pair A B ⋙ F) :=
      { pt := PUnit.{w + 1}
        π :=
          { app := fun j => match j with
              | ⟨WalkingPair.left⟩ => TypeCat.ofHom fun _ => q.1
              | ⟨WalkingPair.right⟩ => TypeCat.ofHom fun _ => q.2
            naturality := fun i j e => by
              have : i = j := Discrete.ext (Discrete.eq_of_hom e)
              subst this
              have : e = 𝟙 i := Subsingleton.elim _ _
              subst this; simp } }
    refine Prod.ext ?_ ?_
    · exact ConcreteCategory.congr_hom (CC := fun T : Type w => T)
        (hc.fac c' ⟨WalkingPair.left⟩) PUnit.unit
    · exact ConcreteCategory.congr_hom (CC := fun T : Type w => T)
        (hc.fac c' ⟨WalkingPair.right⟩) PUnit.unit

private lemma natTrans_app_map {C : Type w} [Category.{w} C] {F G : Cᵒᵖ ⥤ Type w}
    (α : F ⟶ G) {X Y : Cᵒᵖ} (h : X ⟶ Y) (x : F.obj X) :
    α.app Y (F.map h x) = G.map h (α.app X x) :=
  ConcreteCategory.congr_hom (CC := fun T : Type w => T) (α.naturality h) x

private lemma map_id_apply {C : Type w} [Category.{w} C] (F : Cᵒᵖ ⥤ Type w)
    (X : Cᵒᵖ) (x : F.obj X) : F.map (𝟙 X) x = x :=
  ConcreteCategory.congr_hom (CC := fun T : Type w => T) (F.map_id X) x

private lemma map_comp_apply {C : Type w} [Category.{w} C] (F : Cᵒᵖ ⥤ Type w)
    {X Y Z : Cᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) (x : F.obj X) :
    F.map (f ≫ g) x = F.map g (F.map f x) :=
  ConcreteCategory.congr_hom (CC := fun T : Type w => T) (F.map_comp f g) x

section SheafOverPi

variable {D : Type w} [Category.{w} D] {K : GrothendieckTopology D}
variable {Vhat X : Sheaf K (Type w)}

private def fiberPresheaf (pHat : Vhat ⟶ X) (W : D) (x : X.obj.obj (op W)) : Dᵒᵖ ⥤ Type w where
  obj W' := { q : (W'.unop ⟶ W) × Vhat.obj.obj W' //
    pHat.hom.app W' q.2 = X.obj.map q.1.op x }
  map {W₁ W₂} h := TypeCat.ofHom fun q =>
    ⟨(h.unop ≫ q.1.1, Vhat.obj.map h q.1.2), by
      rw [natTrans_app_map pHat.hom h q.1.2, q.2]
      exact (map_comp_apply X.obj q.1.1.op h x).symm⟩
  map_id W' := ConcreteCategory.hom_ext _ _ fun q => Subtype.ext <|
    Prod.ext (Category.id_comp q.1.1) (map_id_apply Vhat.obj W' q.1.2)
  map_comp {W₁ W₂ W₃} h₁ h₂ := ConcreteCategory.hom_ext _ _ fun q => Subtype.ext <|
    Prod.ext (Category.assoc h₂.unop h₁.unop q.1.1) (map_comp_apply Vhat.obj h₁ h₂ q.1.2)

private def fiberProj (pHat : Vhat ⟶ X) (W : D) (x : X.obj.obj (op W)) :
    fiberPresheaf pHat W x ⟶ Vhat.obj where
  app _ := TypeCat.ofHom fun q => q.1.2
  naturality _ _ _ := rfl

private def fiberRestrict (pHat : Vhat ⟶ X) {W₁ W₂ : Dᵒᵖ} (g : W₁ ⟶ W₂) (x : X.obj.obj W₁) :
    fiberPresheaf pHat W₂.unop (X.obj.map g x) ⟶ fiberPresheaf pHat W₁.unop x where
  app _ := TypeCat.ofHom fun q =>
    ⟨(q.1.1 ≫ g.unop, q.1.2), by
      rw [q.2]
      exact (map_comp_apply X.obj g q.1.1.op x).symm⟩
  naturality _ _ h := ConcreteCategory.hom_ext _ _ fun q => by
    change (⟨((h.unop ≫ q.1.1) ≫ g.unop, Vhat.obj.map h q.1.2), _⟩ :
      (fiberPresheaf pHat W₁.unop x).obj _) =
      ⟨(h.unop ≫ (q.1.1 ≫ g.unop), Vhat.obj.map h q.1.2), _⟩
    exact Subtype.ext (Prod.ext (Category.assoc _ _ _) rfl)

private lemma pi_sigma_ext {pHat : Vhat ⟶ X} {Y : Over Vhat} {W : Dᵒᵖ}
    {s₁ s₂ : Σ x : X.obj.obj W,
      { α : fiberPresheaf pHat W.unop x ⟶ Y.left.obj //
        α ≫ Y.hom.hom = fiberProj pHat W.unop x }}
    (hx : s₁.1 = s₂.1)
    (hα : ∀ (W' : Dᵒᵖ) (q₁ : (fiberPresheaf pHat W.unop s₁.1).obj W')
      (q₂ : (fiberPresheaf pHat W.unop s₂.1).obj W'),
      q₁.1 = q₂.1 → s₁.2.1.app W' q₁ = s₂.2.1.app W' q₂) : s₁ = s₂ := by
  rcases s₁ with ⟨x₁, ⟨α₁, h₁⟩⟩
  rcases s₂ with ⟨x₂, ⟨α₂, h₂⟩⟩
  dsimp only at hx
  subst hx
  congr 1; apply Subtype.ext
  apply NatTrans.ext; funext W'; apply ConcreteCategory.hom_ext; intro q
  exact hα W' q q rfl

private def piPresheaf (pHat : Vhat ⟶ X) (Y : Over Vhat) : Dᵒᵖ ⥤ Type w where
  obj W := Σ x : X.obj.obj W,
    { α : fiberPresheaf pHat W.unop x ⟶ Y.left.obj //
      α ≫ Y.hom.hom = fiberProj pHat W.unop x }
  map {W₁ W₂} g := TypeCat.ofHom fun s =>
    ⟨X.obj.map g s.1, ⟨fiberRestrict pHat g s.1 ≫ s.2.1, by
      rw [Category.assoc, s.2.2]
      apply NatTrans.ext; funext W'; exact ConcreteCategory.hom_ext _ _ fun q => by
        dsimp only [fiberRestrict, fiberProj, NatTrans.comp_app]; rfl⟩⟩
  map_id W := ConcreteCategory.hom_ext _ _ fun s =>
    pi_sigma_ext (map_id_apply X.obj W s.1) fun W' q₁ q₂ hq => by
      change s.2.1.app W' ⟨(q₁.1.1 ≫ 𝟙 W.unop, q₁.1.2), _⟩ = s.2.1.app W' q₂
      congr 1; apply Subtype.ext
      change (q₁.1.1 ≫ 𝟙 W.unop, q₁.1.2) = q₂.1
      rw [Category.comp_id]; exact hq
  map_comp {W₁ W₂ W₃} g₁ g₂ := ConcreteCategory.hom_ext _ _ fun s =>
    pi_sigma_ext (map_comp_apply X.obj g₁ g₂ s.1) fun W' q₁ q₂ hq => by
      change s.2.1.app W' ⟨(q₁.1.1 ≫ g₂.unop ≫ g₁.unop, q₁.1.2), _⟩ =
        s.2.1.app W' ⟨((q₂.1.1 ≫ g₂.unop) ≫ g₁.unop, q₂.1.2), _⟩
      congr 1; apply Subtype.ext
      change (q₁.1.1 ≫ g₂.unop ≫ g₁.unop, q₁.1.2) = ((q₂.1.1 ≫ g₂.unop) ≫ g₁.unop, q₂.1.2)
      have hq1 := congrArg Prod.fst hq
      have hq2 := congrArg Prod.snd hq
      exact Prod.ext (by rw [← Category.assoc, hq1]) hq2

private lemma piPresheaf_isSheaf (pHat : Vhat ⟶ X) (Y : Over Vhat) :
    Presheaf.IsSheaf K (piPresheaf pHat Y) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro W S hS t ht
  let tX : Presieve.FamilyOfElements X.obj S.arrows := fun _ f hf => (t f hf).1
  have htX : tX.Compatible := fun _ _ _ g₁ g₂ _ _ hf₁ hf₂ hcomm =>
    congrArg Sigma.fst (ht g₁ g₂ hf₁ hf₂ hcomm)
  have hXsh : Presieve.IsSheafFor X.obj S.arrows :=
    (isSheaf_iff_isSheaf_of_type K X.obj).mp X.property S hS
  obtain ⟨x, hx_amalg, hx_uniq⟩ := hXsh tX htX
  have hYsh := (isSheaf_iff_isSheaf_of_type K Y.left.obj).mp Y.left.property
  have hglue : ∀ (W' : Dᵒᵖ) (q : (fiberPresheaf pHat W x).obj W'),
      ∃! y : Y.left.obj.obj W',
        ∀ ⦃Z : D⦄ (h : Z ⟶ W'.unop) (hh : S.arrows (h ≫ q.1.1)),
          Y.left.obj.map h.op y =
            (t (h ≫ q.1.1) hh).2.1.app (op Z)
              ⟨(𝟙 Z, Vhat.obj.map h.op q.1.2), by
                rw [natTrans_app_map pHat.hom h.op q.1.2, q.2,
                  ← map_comp_apply X.obj q.1.1.op h.op x]
                change X.obj.map (h ≫ q.1.1).op x = X.obj.map (𝟙 (op Z)) (t (h ≫ q.1.1) hh).1
                rw [hx_amalg (h ≫ q.1.1) hh, map_id_apply]⟩ := by
    intro W' q
    let S' : Sieve W'.unop := S.pullback q.1.1
    have hS' : S' ∈ K W'.unop := K.pullback_stable q.1.1 hS
    let tY : Presieve.FamilyOfElements Y.left.obj S'.arrows := fun Z h hh =>
      (t (h ≫ q.1.1) hh).2.1.app (op Z)
        ⟨(𝟙 Z, Vhat.obj.map h.op q.1.2), by
          rw [natTrans_app_map pHat.hom h.op q.1.2, q.2,
            ← map_comp_apply X.obj q.1.1.op h.op x]
          change X.obj.map (h ≫ q.1.1).op x = X.obj.map (𝟙 (op Z)) (t (h ≫ q.1.1) hh).1
          rw [hx_amalg (h ≫ q.1.1) hh, map_id_apply]⟩
    have htY : tY.Compatible := by
      intro Z₁ Z₂ U k₁ k₂ h₁ h₂ hh₁ hh₂ hcomm
      have hh₁' : S.arrows (h₁ ≫ q.1.1) := hh₁
      have hh₂' : S.arrows (h₂ ≫ q.1.1) := hh₂
      dsimp only [tY]
      have hn1 := (natTrans_app_map (t (h₁ ≫ q.1.1) hh₁').2.1 k₁.op
        ⟨(𝟙 Z₁, Vhat.obj.map h₁.op q.1.2), by
          rw [natTrans_app_map pHat.hom h₁.op q.1.2, q.2, ← map_comp_apply X.obj q.1.1.op h₁.op x]
          change X.obj.map (h₁ ≫ q.1.1).op x = X.obj.map (𝟙 (op Z₁)) (t (h₁ ≫ q.1.1) hh₁').1
          rw [hx_amalg (h₁ ≫ q.1.1) hh₁', map_id_apply]⟩).symm
      have hn2 := (natTrans_app_map (t (h₂ ≫ q.1.1) hh₂').2.1 k₂.op
        ⟨(𝟙 Z₂, Vhat.obj.map h₂.op q.1.2), by
          rw [natTrans_app_map pHat.hom h₂.op q.1.2, q.2, ← map_comp_apply X.obj q.1.1.op h₂.op x]
          change X.obj.map (h₂ ≫ q.1.1).op x = X.obj.map (𝟙 (op Z₂)) (t (h₂ ≫ q.1.1) hh₂').1
          rw [hx_amalg (h₂ ≫ q.1.1) hh₂', map_id_apply]⟩).symm
      rw [hn1, hn2]
      have hcomm' : k₁ ≫ (h₁ ≫ q.1.1) = k₂ ≫ (h₂ ≫ q.1.1) := by
        rw [← Category.assoc, ← Category.assoc, hcomm]
      have ht_eq := ht k₁ k₂ hh₁ hh₂ hcomm'
      have hcomp_v : Vhat.obj.map k₁.op (Vhat.obj.map h₁.op q.1.2) =
          Vhat.obj.map k₂.op (Vhat.obj.map h₂.op q.1.2) := by
        rw [← map_comp_apply Vhat.obj h₁.op k₁.op, ← map_comp_apply Vhat.obj h₂.op k₂.op]
        change Vhat.obj.map (k₁ ≫ h₁).op q.1.2 = Vhat.obj.map (k₂ ≫ h₂).op q.1.2
        rw [hcomm]
      have hmap_eval : ∀ {Z : D} (h : Z ⟶ W'.unop) (hh : S.arrows (h ≫ q.1.1))
          (k : U ⟶ Z) (hpr₁ hpr₂),
          ((piPresheaf pHat Y).map k.op (t (h ≫ q.1.1) hh)).2.1.app (op U)
            ⟨(𝟙 U, Vhat.obj.map k.op (Vhat.obj.map h.op q.1.2)), hpr₁⟩ =
          (t (h ≫ q.1.1) hh).2.1.app (op U)
            ⟨(k ≫ 𝟙 Z, Vhat.obj.map k.op (Vhat.obj.map h.op q.1.2)), hpr₂⟩ := by
        intro Z h hh k hpr₁ hpr₂
        change (t (h ≫ q.1.1) hh).2.1.app (op U) ⟨(𝟙 U ≫ k, _), _⟩ = _
        congr 1; apply Subtype.ext
        exact Prod.ext ((Category.id_comp k).trans (Category.comp_id k).symm) rfl
      have hpr₁ : pHat.hom.app (op U) (Vhat.obj.map k₁.op (Vhat.obj.map h₁.op q.1.2)) =
          X.obj.map (𝟙 U).op ((piPresheaf pHat Y).map k₁.op (t (h₁ ≫ q.1.1) hh₁)).1 := by
        rw [← map_comp_apply Vhat.obj h₁.op k₁.op]
        change pHat.hom.app (op U) (Vhat.obj.map (k₁ ≫ h₁).op q.1.2) = _
        rw [natTrans_app_map pHat.hom (k₁ ≫ h₁).op q.1.2, q.2,
          ← map_comp_apply X.obj q.1.1.op (k₁ ≫ h₁).op x]
        have h1 : (q.1.1.op ≫ (k₁ ≫ h₁).op) = ((h₁ ≫ q.1.1).op ≫ k₁.op) := by
          change ((k₁ ≫ h₁) ≫ q.1.1).op = (k₁ ≫ (h₁ ≫ q.1.1)).op
          rw [Category.assoc]
        rw [h1, map_comp_apply X.obj (h₁ ≫ q.1.1).op k₁.op x, hx_amalg (h₁ ≫ q.1.1) hh₁]
        exact (map_id_apply X.obj (op U) _).symm
      have hpr₂ : pHat.hom.app (op U) (Vhat.obj.map k₂.op (Vhat.obj.map h₂.op q.1.2)) =
          X.obj.map (𝟙 U).op ((piPresheaf pHat Y).map k₂.op (t (h₂ ≫ q.1.1) hh₂)).1 := by
        rw [← hcomp_v, hpr₁, ht_eq]
      change (t (h₁ ≫ q.1.1) hh₁).2.1.app (op U) ⟨(k₁ ≫ 𝟙 Z₁, Vhat.obj.map k₁.op (Vhat.obj.map h₁.op q.1.2)), _⟩ =
        (t (h₂ ≫ q.1.1) hh₂).2.1.app (op U) ⟨(k₂ ≫ 𝟙 Z₂, Vhat.obj.map k₂.op (Vhat.obj.map h₂.op q.1.2)), _⟩
      rw [← hmap_eval h₁ hh₁ k₁ hpr₁ _, ← hmap_eval h₂ hh₂ k₂ hpr₂ _]
      generalize h1 : (piPresheaf pHat Y).map k₁.op (t (h₁ ≫ q.1.1) hh₁) = s₁ at ht_eq hpr₁ ⊢
      generalize h2 : (piPresheaf pHat Y).map k₂.op (t (h₂ ≫ q.1.1) hh₂) = s₂ at ht_eq hpr₂ ⊢
      subst ht_eq
      congr 1; apply Subtype.ext; exact Prod.ext rfl hcomp_v
    exact hYsh S' hS' tY htY
  let α : fiberPresheaf pHat W x ⟶ Y.left.obj :=
    { app := fun W' => TypeCat.ofHom fun q => (hglue W' q).choose
      naturality := fun {W₁ W₂} k => ConcreteCategory.hom_ext _ _ fun q => by
        apply (hglue W₂ ((fiberPresheaf pHat W x).map k q)).unique
        · exact (hglue W₂ ((fiberPresheaf pHat W x).map k q)).choose_spec.1
        · intro Z h hh
          have hh' : S.arrows ((h ≫ k.unop) ≫ q.1.1) := by
            rw [Category.assoc]; exact hh
          have hspec := (hglue W₁ q).choose_spec.1 (h ≫ k.unop) hh'
          change Y.left.obj.map h.op (Y.left.obj.map k ((hglue W₁ q).choose)) = _
          rw [← map_comp_apply Y.left.obj k h.op]
          have hcomp : (k ≫ h.op) = (h ≫ k.unop).op := rfl
          rw [hcomp, hspec]
          have hcompv : Vhat.obj.map (h ≫ k.unop).op q.1.2 =
              Vhat.obj.map h.op (Vhat.obj.map k q.1.2) :=
            map_comp_apply Vhat.obj k h.op q.1.2
          have hfg : ∀ {f₁ f₂ : Z ⟶ W} (hf : f₁ = f₂) (hh₁ : S.arrows f₁) (hh₂ : S.arrows f₂)
              (v₁ v₂ : Vhat.obj.obj (op Z)) (hv : v₁ = v₂) h1 h2,
              (t f₁ hh₁).2.1.app (op Z) ⟨(𝟙 Z, v₁), h1⟩ =
                (t f₂ hh₂).2.1.app (op Z) ⟨(𝟙 Z, v₂), h2⟩ := by
            intro f₁ f₂ hf hh₁ hh₂ v₁ v₂ hv h1 h2; subst hf; subst hv; rfl
          exact hfg (Category.assoc h k.unop q.1.1) hh' hh _ _ hcompv _ _ }
  have hα_proj : α ≫ Y.hom.hom = fiberProj pHat W x := by
    ext W' q
    have hVsh := (isSheaf_iff_isSheaf_of_type K Vhat.obj).mp Vhat.property
      (S.pullback q.1.1) (K.pullback_stable q.1.1 hS)
    apply hVsh.isSeparatedFor.ext
    intro Z h hh
    change Vhat.obj.map h.op (Y.hom.hom.app W' ((hglue W' q).choose)) =
      Vhat.obj.map h.op q.1.2
    rw [← natTrans_app_map Y.hom.hom h.op ((hglue W' q).choose),
      (hglue W' q).choose_spec.1 h hh]
    exact ConcreteCategory.congr_hom (CC := fun T : Type w => T)
      (congrArg (fun m => m.app (op Z)) (t (h ≫ q.1.1) hh).2.2) _
  refine ⟨⟨x, ⟨α, hα_proj⟩⟩, ?_, ?_⟩
  · intro Z f hf
    refine pi_sigma_ext (hx_amalg f hf) fun W' q₁ q₂ hq => ?_
    let qW : (fiberPresheaf pHat W x).obj W' :=
      ⟨(q₁.1.1 ≫ f, q₁.1.2), by
        have hq1 : pHat.hom.app W' q₁.1.2 = X.obj.map q₁.1.1.op (X.obj.map f.op x) := q₁.2
        rw [hq1, ← map_comp_apply X.obj f.op q₁.1.1.op x]; rfl⟩
    change (hglue W' qW).choose = (t f hf).2.1.app W' q₂
    apply (hglue W' qW).unique (hglue W' qW).choose_spec.1
    intro U h hh
    have hn := (natTrans_app_map (t f hf).2.1 h.op q₂).symm
    rw [hn]
    have hcomm : (h ≫ q₁.1.1) ≫ f = 𝟙 U ≫ (h ≫ (q₁.1.1 ≫ f)) := by simp [Category.assoc]
    have ht_eq := ht (h ≫ q₁.1.1) (𝟙 U) hf hh hcomm
    have hpr : pHat.hom.app (op U) (Vhat.obj.map h.op q₁.1.2) =
        X.obj.map (𝟙 U).op ((piPresheaf pHat Y).map (h ≫ q₁.1.1).op (t f hf)).1 := by
      have hq1 : pHat.hom.app W' q₁.1.2 = X.obj.map q₁.1.1.op (X.obj.map f.op x) := q₁.2
      rw [natTrans_app_map pHat.hom h.op q₁.1.2, hq1, hx_amalg f hf,
        ← map_comp_apply X.obj q₁.1.1.op h.op (t f hf).1]
      exact (map_id_apply X.obj (op U) _).symm
    have hmap_eval : ∀ hpr',
        ((piPresheaf pHat Y).map (h ≫ q₁.1.1).op (t f hf)).2.1.app (op U)
          ⟨(𝟙 U, Vhat.obj.map h.op q₁.1.2), hpr⟩ =
        (t f hf).2.1.app (op U) ⟨(h ≫ q₂.1.1, Vhat.obj.map h.op q₂.1.2), hpr'⟩ := by
      intro hpr'
      change (t f hf).2.1.app (op U) ⟨(𝟙 U ≫ (h ≫ q₁.1.1), Vhat.obj.map h.op q₁.1.2), _⟩ = _
      congr 1; apply Subtype.ext
      change (𝟙 U ≫ (h ≫ q₁.1.1), Vhat.obj.map h.op q₁.1.2) = (h ≫ q₂.1.1, Vhat.obj.map h.op q₂.1.2)
      exact Prod.ext (by rw [Category.id_comp, congrArg Prod.fst hq])
        (congrArg (Vhat.obj.map h.op) (congrArg Prod.snd hq))
    change (t f hf).2.1.app (op U) ⟨(h ≫ q₂.1.1, Vhat.obj.map h.op q₂.1.2), _⟩ = _
    rw [← hmap_eval _]
    have hstep : ∀ {s₁ s₂ : (piPresheaf pHat Y).obj (op U)} (hs : s₁ = s₂)
        (r₁ : (fiberPresheaf pHat U s₁.1).obj (op U))
        (r₂ : (fiberPresheaf pHat U s₂.1).obj (op U)),
        r₁.1 = r₂.1 → s₁.2.1.app (op U) r₁ = s₂.2.1.app (op U) r₂ := by
      intro s₁ s₂ hs r₁ r₂ hr; subst hs; congr 1; exact Subtype.ext hr
    have hstep' := hstep ht_eq ⟨(𝟙 U, Vhat.obj.map h.op q₁.1.2), hpr⟩
      ⟨(𝟙 U, Vhat.obj.map h.op qW.1.2), by
        have hqW : pHat.hom.app (op U) (Vhat.obj.map h.op qW.1.2) =
            X.obj.map (𝟙 U).op ((piPresheaf pHat Y).map (𝟙 U).op (t (h ≫ qW.1.1) hh)).1 := by
          rw [← ht_eq]; exact hpr
        exact hqW⟩ rfl
    refine hstep'.trans ?_
    change (t (h ≫ qW.1.1) hh).2.1.app (op U) ⟨(𝟙 U ≫ 𝟙 U, Vhat.obj.map h.op qW.1.2), _⟩ = _
    congr 1; apply Subtype.ext
    change (𝟙 U ≫ 𝟙 U, Vhat.obj.map h.op qW.1.2) = (𝟙 U, Vhat.obj.map h.op qW.1.2)
    exact Prod.ext (Category.id_comp _) rfl
  · intro s hs
    have hs1 : s.1 = x := hx_uniq s.1 (fun Z f hf => congrArg Sigma.fst (hs f hf))
    refine pi_sigma_ext hs1 fun W' q₁ q₂ hq => ?_
    apply (hglue W' q₂).unique _ (hglue W' q₂).choose_spec.1
    intro Z h hh
    have hn := (natTrans_app_map s.2.1 h.op q₁).symm
    rw [hn]
    have hsf := hs (h ≫ q₂.1.1) hh
    have hpr : pHat.hom.app (op Z) (Vhat.obj.map h.op q₂.1.2) =
        X.obj.map (𝟙 Z).op ((piPresheaf pHat Y).map (h ≫ q₂.1.1).op s).1 := by
      have hq2 : pHat.hom.app W' q₂.1.2 = X.obj.map q₂.1.1.op s.1 :=
        q₂.2.trans (congrArg (X.obj.map q₂.1.1.op) hs1.symm)
      rw [natTrans_app_map pHat.hom h.op q₂.1.2, hq2,
        ← map_comp_apply X.obj q₂.1.1.op h.op s.1]
      exact (map_id_apply X.obj (op Z) _).symm
    have hmap_eval : ∀ hpr', ((piPresheaf pHat Y).map (h ≫ q₂.1.1).op s).2.1.app (op Z)
        ⟨(𝟙 Z, Vhat.obj.map h.op q₂.1.2), hpr⟩ =
        s.2.1.app (op Z) ⟨(h ≫ q₁.1.1, Vhat.obj.map h.op q₁.1.2), hpr'⟩ := by
      intro hpr'
      change s.2.1.app (op Z) ⟨(𝟙 Z ≫ (h ≫ q₂.1.1), Vhat.obj.map h.op q₂.1.2), _⟩ = _
      congr 1; apply Subtype.ext
      change (𝟙 Z ≫ (h ≫ q₂.1.1), Vhat.obj.map h.op q₂.1.2) = (h ≫ q₁.1.1, Vhat.obj.map h.op q₁.1.2)
      exact Prod.ext (by rw [Category.id_comp, (congrArg Prod.fst hq).symm])
        (congrArg (Vhat.obj.map h.op) (congrArg Prod.snd hq).symm)
    change s.2.1.app (op Z) ⟨(h ≫ q₁.1.1, Vhat.obj.map h.op q₁.1.2), _⟩ = _
    rw [← hmap_eval _]
    have hstep : ∀ {s₁ s₂ : (piPresheaf pHat Y).obj (op Z)} (hs : s₁ = s₂)
        (r₁ : (fiberPresheaf pHat Z s₁.1).obj (op Z))
        (r₂ : (fiberPresheaf pHat Z s₂.1).obj (op Z)),
        r₁.1 = r₂.1 → s₁.2.1.app (op Z) r₁ = s₂.2.1.app (op Z) r₂ := by
      intro s₁ s₂ hs r₁ r₂ hr; subst hs; congr 1; exact Subtype.ext hr
    exact hstep hsf _ _ rfl

private def piSheaf (pHat : Vhat ⟶ X) (Y : Over Vhat) : Sheaf K (Type w) :=
  ⟨piPresheaf pHat Y, piPresheaf_isSheaf pHat Y⟩

private def piFunctor (pHat : Vhat ⟶ X) : Over Vhat ⥤ Over X where
  obj Y := Over.mk
    (ObjectProperty.homMk ({ app := fun _ => TypeCat.ofHom Sigma.fst, naturality := fun _ _ _ => rfl } :
      (piSheaf pHat Y).obj ⟶ X.obj) : piSheaf pHat Y ⟶ X)
  map {Y₁ Y₂} k := Over.homMk
    (ObjectProperty.homMk
      ({ app := fun W => TypeCat.ofHom fun s =>
          ⟨s.1, ⟨s.2.1 ≫ k.left.hom, by
            rw [Category.assoc]
            have hw : k.left.hom ≫ Y₂.hom.hom = Y₁.hom.hom := congrArg (fun m => m.hom) (Over.w k)
            rw [hw, s.2.2]⟩⟩
         naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun s =>
          Sigma.ext rfl (heq_of_eq <| Subtype.ext <| by ext _ _; rfl) } :
        (piSheaf pHat Y₁).obj ⟶ (piSheaf pHat Y₂).obj) : piSheaf pHat Y₁ ⟶ piSheaf pHat Y₂)
    (by
      apply ObjectProperty.hom_ext; apply NatTrans.ext; funext W
      exact ConcreteCategory.hom_ext _ _ fun s => rfl)
  map_id _ := by
    ext1; apply ObjectProperty.hom_ext
    apply NatTrans.ext; funext W; exact ConcreteCategory.hom_ext _ _ fun s => rfl
  map_comp _ _ := by
    ext1; apply ObjectProperty.hom_ext
    apply NatTrans.ext; funext W; exact ConcreteCategory.hom_ext _ _ fun s => rfl

private def sheafPullbackEquiv (pHat : Vhat ⟶ X) (Z : Over X) (W : Dᵒᵖ) :
    ((Over.pullback pHat).obj Z).left.obj.obj W ≃
      { q : Z.left.obj.obj W × Vhat.obj.obj W //
        Z.hom.hom.app W q.1 = pHat.hom.app W q.2 } :=
  let F : Sheaf K (Type w) ⥤ Type w := sheafToPresheaf K (Type w) ⋙ (evaluation _ _).obj W
  typePullbackEquiv F (isLimitOfPreserves F (pullbackIsPullback Z.hom pHat))

private def pullbackPiToFun (pHat : Vhat ⟶ X) {Z : Over X} {Y : Over Vhat}
    (Φ : (Over.pullback pHat).obj Z ⟶ Y) : Z ⟶ (piFunctor pHat).obj Y :=
  Over.homMk
    (ObjectProperty.homMk
      ({ app := fun W => TypeCat.ofHom fun z =>
          ⟨Z.hom.hom.app W z,
            ⟨{ app := fun W' => TypeCat.ofHom fun q =>
                 Φ.left.hom.app W' ((sheafPullbackEquiv pHat Z W').symm
                   ⟨(Z.left.obj.map q.1.1.op z, q.1.2), by
                     rw [natTrans_app_map Z.hom.hom q.1.1.op z, q.2]⟩)
               naturality := fun {W₁ W₂} h => ConcreteCategory.hom_ext _ _ fun q => by
                 change Φ.left.hom.app W₂ ((sheafPullbackEquiv pHat Z W₂).symm _) =
                   Y.left.obj.map h (Φ.left.hom.app W₁ ((sheafPullbackEquiv pHat Z W₁).symm _))
                 rw [← natTrans_app_map Φ.left.hom h]
                 apply congrArg (Φ.left.hom.app W₂)
                 apply (sheafPullbackEquiv pHat Z W₂).injective
                 rw [Equiv.apply_symm_apply]
                 apply Subtype.ext
                 refine Prod.ext ?_ ?_
                 · change Z.left.obj.map (h.unop ≫ q.1.1).op z =
                     (pullback.fst (f := Z.hom) (g := pHat)).hom.app W₂
                       ((pullback Z.hom pHat).obj.map h _)
                   rw [natTrans_app_map (pullback.fst (f := Z.hom) (g := pHat)).hom h]
                   have h1 : (pullback.fst (f := Z.hom) (g := pHat)).hom.app W₁
                       ((sheafPullbackEquiv pHat Z W₁).symm
                         ⟨(Z.left.obj.map q.1.1.op z, q.1.2), by
                           rw [natTrans_app_map Z.hom.hom q.1.1.op z, q.2]⟩) =
                       Z.left.obj.map q.1.1.op z :=
                     congrArg (fun u => u.1.1) (Equiv.apply_symm_apply (sheafPullbackEquiv pHat Z W₁)
                       ⟨(Z.left.obj.map q.1.1.op z, q.1.2), by
                         rw [natTrans_app_map Z.hom.hom q.1.1.op z, q.2]⟩)
                   rw [h1, ← map_comp_apply Z.left.obj q.1.1.op h z]; rfl
                 · change Vhat.obj.map h q.1.2 =
                     (pullback.snd (f := Z.hom) (g := pHat)).hom.app W₂
                       ((pullback Z.hom pHat).obj.map h _)
                   rw [natTrans_app_map (pullback.snd (f := Z.hom) (g := pHat)).hom h]
                   have h1 : (pullback.snd (f := Z.hom) (g := pHat)).hom.app W₁
                       ((sheafPullbackEquiv pHat Z W₁).symm
                         ⟨(Z.left.obj.map q.1.1.op z, q.1.2), by
                           rw [natTrans_app_map Z.hom.hom q.1.1.op z, q.2]⟩) = q.1.2 :=
                     congrArg (fun u => u.1.2) (Equiv.apply_symm_apply (sheafPullbackEquiv pHat Z W₁)
                       ⟨(Z.left.obj.map q.1.1.op z, q.1.2), by
                         rw [natTrans_app_map Z.hom.hom q.1.1.op z, q.2]⟩)
                   rw [h1] },
             by
               apply NatTrans.ext; funext W'; apply ConcreteCategory.hom_ext; intro q
               have hw := ConcreteCategory.congr_hom (CC := fun T : Type w => T)
                 (congrArg (fun m => m.hom.app W') (Over.w Φ))
                 ((sheafPullbackEquiv pHat Z W').symm
                   ⟨(Z.left.obj.map q.1.1.op z, q.1.2), by
                     rw [natTrans_app_map Z.hom.hom q.1.1.op z, q.2]⟩)
               change ((Φ.left ≫ Y.hom).hom.app W') ((sheafPullbackEquiv pHat Z W').symm _) = q.1.2
               rw [hw]
               exact congrArg (fun u => u.1.2) (Equiv.apply_symm_apply (sheafPullbackEquiv pHat Z W') _)⟩⟩
         naturality := fun {W₁ W₂} g => ConcreteCategory.hom_ext _ _ fun z => by
          have hnatZ := natTrans_app_map Z.hom.hom g z
          refine pi_sigma_ext hnatZ fun W' q₁ q₂ hq => ?_
          change Φ.left.hom.app W' ((sheafPullbackEquiv pHat Z W').symm _) =
            Φ.left.hom.app W' ((sheafPullbackEquiv pHat Z W').symm _)
          apply congrArg (Φ.left.hom.app W')
          apply congrArg (sheafPullbackEquiv pHat Z W').symm
          apply Subtype.ext
          change (Z.left.obj.map q₁.1.1.op (Z.left.obj.map g z), q₁.1.2) =
            (Z.left.obj.map (q₂.1.1 ≫ g.unop).op z, q₂.1.2)
          have hq1 := congrArg Prod.fst hq
          have hq2 := congrArg Prod.snd hq
          exact Prod.ext (by rw [← hq1]; exact (map_comp_apply Z.left.obj g q₁.1.1.op z).symm) hq2 } :
        Z.left.obj ⟶ piPresheaf pHat Y))
    (by
      apply ObjectProperty.hom_ext; apply NatTrans.ext; funext W
      exact ConcreteCategory.hom_ext _ _ fun z => rfl)

private lemma pi_eval_eq {pHat : Vhat ⟶ X} {Y : Over Vhat} {W : Dᵒᵖ}
    {s₁ s₂ : (piPresheaf pHat Y).obj W} (hs : s₁ = s₂)
    (q₁ : (fiberPresheaf pHat W.unop s₁.1).obj W)
    (q₂ : (fiberPresheaf pHat W.unop s₂.1).obj W)
    (hq : q₁.1 = q₂.1) : s₁.2.1.app W q₁ = s₂.2.1.app W q₂ := by
  subst hs; congr 1; exact Subtype.ext hq

private def pullbackPiInvFun (pHat : Vhat ⟶ X) {Z : Over X} {Y : Over Vhat}
    (Ψ : Z ⟶ (piFunctor pHat).obj Y) : (Over.pullback pHat).obj Z ⟶ Y :=
  let Ψhom : Z.left.obj ⟶ piPresheaf pHat Y := Ψ.left.hom
  Over.homMk
    (ObjectProperty.homMk
      ({ app := fun W => TypeCat.ofHom fun u =>
          let z := (sheafPullbackEquiv pHat Z W u).1.1
          let v := (sheafPullbackEquiv pHat Z W u).1.2
          have hw : (Ψhom.app W z).1 = Z.hom.hom.app W z :=
            ConcreteCategory.congr_hom (CC := fun T : Type w => T)
              (congrArg (fun m => m.hom.app W) (Over.w Ψ)) z
          (Ψhom.app W z).2.1.app W ⟨(𝟙 W.unop, v), by
            dsimp only
            rw [← (sheafPullbackEquiv pHat Z W u).2, ← hw, op_id, map_id_apply]⟩
         naturality := fun {W₁ W₂} h => ConcreteCategory.hom_ext _ _ fun u => by
          have hnatΨ := natTrans_app_map Ψhom h ((sheafPullbackEquiv pHat Z W₁ u).1.1)
          have hfst : (sheafPullbackEquiv pHat Z W₂
              (((Over.pullback pHat).obj Z).left.obj.map h u)).1.1 =
              Z.left.obj.map h ((sheafPullbackEquiv pHat Z W₁ u).1.1) :=
            natTrans_app_map (pullback.fst (f := Z.hom) (g := pHat)).hom h u
          have hsnd : (sheafPullbackEquiv pHat Z W₂
              (((Over.pullback pHat).obj Z).left.obj.map h u)).1.2 =
              Vhat.obj.map h ((sheafPullbackEquiv pHat Z W₁ u).1.2) :=
            natTrans_app_map (pullback.snd (f := Z.hom) (g := pHat)).hom h u
          have hnat2 := natTrans_app_map (Ψhom.app W₁ (sheafPullbackEquiv pHat Z W₁ u).1.1).2.1 h
            ⟨(𝟙 W₁.unop, (sheafPullbackEquiv pHat Z W₁ u).1.2), by
              have hw1 : (Ψhom.app W₁ (sheafPullbackEquiv pHat Z W₁ u).1.1).1 =
                  Z.hom.hom.app W₁ (sheafPullbackEquiv pHat Z W₁ u).1.1 :=
                ConcreteCategory.congr_hom (CC := fun T : Type w => T)
                  (congrArg (fun m => m.hom.app W₁) (Over.w Ψ)) _
              dsimp only
              rw [← (sheafPullbackEquiv pHat Z W₁ u).2, ← hw1, op_id, map_id_apply]⟩
          change (Ψhom.app W₂ _).2.1.app W₂ _ = Y.left.obj.map h ((Ψhom.app W₁ _).2.1.app W₁ _)
          rw [← hnat2]
          have hseq : Ψhom.app W₂
              (sheafPullbackEquiv pHat Z W₂ (((Over.pullback pHat).obj Z).left.obj.map h u)).1.1 =
              (piPresheaf pHat Y).map h (Ψhom.app W₁ (sheafPullbackEquiv pHat Z W₁ u).1.1) := by
            rw [hfst, hnatΨ]
          have hstep := pi_eval_eq hseq
            ⟨(𝟙 W₂.unop, (sheafPullbackEquiv pHat Z W₂
                (((Over.pullback pHat).obj Z).left.obj.map h u)).1.2), by
              have hw2 : (Ψhom.app W₂ (sheafPullbackEquiv pHat Z W₂
                  (((Over.pullback pHat).obj Z).left.obj.map h u)).1.1).1 =
                  Z.hom.hom.app W₂ (sheafPullbackEquiv pHat Z W₂
                  (((Over.pullback pHat).obj Z).left.obj.map h u)).1.1 :=
                ConcreteCategory.congr_hom (CC := fun T : Type w => T)
                  (congrArg (fun m => m.hom.app W₂) (Over.w Ψ)) _
              dsimp only
              rw [← (sheafPullbackEquiv pHat Z W₂ _).2, ← hw2, op_id, map_id_apply]⟩
            ⟨(𝟙 W₂.unop, Vhat.obj.map h (sheafPullbackEquiv pHat Z W₁ u).1.2), by
              dsimp only
              rw [← hsnd]
              have hw2 : (Ψhom.app W₂ (sheafPullbackEquiv pHat Z W₂
                  (((Over.pullback pHat).obj Z).left.obj.map h u)).1.1).1 =
                  Z.hom.hom.app W₂ (sheafPullbackEquiv pHat Z W₂
                  (((Over.pullback pHat).obj Z).left.obj.map h u)).1.1 :=
                ConcreteCategory.congr_hom (CC := fun T : Type w => T)
                  (congrArg (fun m => m.hom.app W₂) (Over.w Ψ)) _
              rw [← (sheafPullbackEquiv pHat Z W₂ _).2, ← hw2, hseq, op_id, map_id_apply]⟩
            (Prod.ext rfl hsnd)
          refine hstep.trans ?_
          change (Ψhom.app W₁ _).2.1.app W₂ ⟨(𝟙 W₂.unop ≫ h.unop, _), _⟩ =
            (Ψhom.app W₁ _).2.1.app W₂ ⟨(h.unop ≫ 𝟙 W₁.unop, _), _⟩
          congr 1; apply Subtype.ext
          change (𝟙 W₂.unop ≫ h.unop, _) = (h.unop ≫ 𝟙 W₁.unop, _)
          exact Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm) rfl } :
        ((Over.pullback pHat).obj Z).left.obj ⟶ Y.left.obj))
    (by
      apply ObjectProperty.hom_ext; apply NatTrans.ext; funext W
      apply ConcreteCategory.hom_ext; intro u
      have hw : (Ψhom.app W (sheafPullbackEquiv pHat Z W u).1.1).1 =
          Z.hom.hom.app W (sheafPullbackEquiv pHat Z W u).1.1 :=
        ConcreteCategory.congr_hom (CC := fun T : Type w => T)
          (congrArg (fun m => m.hom.app W) (Over.w Ψ)) _
      have hp := ConcreteCategory.congr_hom (CC := fun T : Type w => T)
        (congrArg (fun m => m.app W)
          (Ψhom.app W (sheafPullbackEquiv pHat Z W u).1.1).2.2)
        ⟨(𝟙 W.unop, (sheafPullbackEquiv pHat Z W u).1.2), by
          dsimp only; rw [← (sheafPullbackEquiv pHat Z W u).2, ← hw, op_id, map_id_apply]⟩
      exact hp)

private def pullbackPiAdj (pHat : Vhat ⟶ X) : Over.pullback pHat ⊣ piFunctor pHat :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun Z Y =>
        { toFun := pullbackPiToFun pHat
          invFun := pullbackPiInvFun pHat
          left_inv := fun Φ => by
            ext1; apply ObjectProperty.hom_ext; apply NatTrans.ext; funext W
            apply ConcreteCategory.hom_ext; intro u
            change Φ.left.hom.app W ((sheafPullbackEquiv pHat Z W).symm _) = Φ.left.hom.app W u
            apply congrArg (Φ.left.hom.app W)
            apply (sheafPullbackEquiv pHat Z W).injective
            rw [Equiv.apply_symm_apply]
            apply Subtype.ext
            exact Prod.ext (map_id_apply Z.left.obj W _) rfl
          right_inv := fun Ψ => by
            let Ψhom : Z.left.obj ⟶ piPresheaf pHat Y := Ψ.left.hom
            ext1; apply ObjectProperty.hom_ext; apply NatTrans.ext; funext W
            apply ConcreteCategory.hom_ext; intro z
            have hw : (Ψhom.app W z).1 = Z.hom.hom.app W z :=
              ConcreteCategory.congr_hom (CC := fun T : Type w => T)
                (congrArg (fun m => m.hom.app W) (Over.w Ψ)) z
            refine pi_sigma_ext hw.symm fun W' q₁ q₂ hq => ?_
            change (Ψhom.app W' _).2.1.app W' _ = (Ψhom.app W z).2.1.app W' q₂
            set u := (sheafPullbackEquiv pHat Z W').symm
              ⟨(Z.left.obj.map q₁.1.1.op z, q₁.1.2), by
                rw [natTrans_app_map Z.hom.hom q₁.1.1.op z, q₁.2]; rfl⟩
            have huf : (sheafPullbackEquiv pHat Z W' u).1.1 = Z.left.obj.map q₁.1.1.op z :=
              congrArg (fun x => x.1.1) (Equiv.apply_symm_apply (sheafPullbackEquiv pHat Z W') _)
            have hus : (sheafPullbackEquiv pHat Z W' u).1.2 = q₁.1.2 :=
              congrArg (fun x => x.1.2) (Equiv.apply_symm_apply (sheafPullbackEquiv pHat Z W') _)
            have hnatΨ := natTrans_app_map Ψhom q₁.1.1.op z
            have hseq : Ψhom.app W' (sheafPullbackEquiv pHat Z W' u).1.1 =
                (piPresheaf pHat Y).map q₁.1.1.op (Ψhom.app W z) := by
              rw [huf, hnatΨ]
            have hstep := pi_eval_eq hseq
              ⟨(𝟙 W'.unop, (sheafPullbackEquiv pHat Z W' u).1.2), by
                have hw' : (Ψhom.app W' (sheafPullbackEquiv pHat Z W' u).1.1).1 =
                    Z.hom.hom.app W' (sheafPullbackEquiv pHat Z W' u).1.1 :=
                  ConcreteCategory.congr_hom (CC := fun T : Type w => T)
                    (congrArg (fun m => m.hom.app W') (Over.w Ψ)) _
                dsimp only
                rw [← (sheafPullbackEquiv pHat Z W' u).2, ← hw', op_id, map_id_apply]⟩
              ⟨(𝟙 W'.unop, q₁.1.2), by
                have hq1 : pHat.hom.app W' q₁.1.2 = X.obj.map q₁.1.1.op (Z.hom.hom.app W z) := q₁.2
                dsimp only
                rw [hq1, ← hw, op_id, map_id_apply]
                rfl⟩
              (Prod.ext rfl hus)
            refine hstep.trans ?_
            change (Ψhom.app W z).2.1.app W' ⟨(𝟙 W'.unop ≫ q₁.1.1, q₁.1.2), _⟩ =
              (Ψhom.app W z).2.1.app W' q₂
            congr 1; apply Subtype.ext
            change (𝟙 W'.unop ≫ q₁.1.1, q₁.1.2) = q₂.1
            rw [Category.id_comp]; exact hq }
      homEquiv_naturality_left_symm := fun {Z' Z Y} f Ψ => by
        let Ψhom : Z.left.obj ⟶ piPresheaf pHat Y := Ψ.left.hom
        ext1; apply ObjectProperty.hom_ext; apply NatTrans.ext; funext W
        apply ConcreteCategory.hom_ext; intro u
        have hfst : (sheafPullbackEquiv pHat Z W (((Over.pullback pHat).map f).left.hom.app W u)).1.1 =
            f.left.hom.app W (sheafPullbackEquiv pHat Z' W u).1.1 := by
          have h1 : ((Over.pullback pHat).map f).left ≫ pullback.fst (f := Z.hom) (g := pHat) =
              pullback.fst (f := Z'.hom) (g := pHat) ≫ f.left := by simp [Over.pullback]
          exact ConcreteCategory.congr_hom (CC := fun T : Type w => T)
            (congrArg (fun m => m.hom.app W) h1) u
        have hsnd : (sheafPullbackEquiv pHat Z W (((Over.pullback pHat).map f).left.hom.app W u)).1.2 =
            (sheafPullbackEquiv pHat Z' W u).1.2 := by
          have h1 : ((Over.pullback pHat).map f).left ≫ pullback.snd (f := Z.hom) (g := pHat) =
              pullback.snd (f := Z'.hom) (g := pHat) := by simp [Over.pullback]
          exact ConcreteCategory.congr_hom (CC := fun T : Type w => T)
            (congrArg (fun m => m.hom.app W) h1) u
        change (Ψhom.app W _).2.1.app W _ = (Ψhom.app W _).2.1.app W _
        exact (pi_eval_eq (congrArg (Ψhom.app W) hfst)
          ⟨(𝟙 W.unop, (sheafPullbackEquiv pHat Z W
              (((Over.pullback pHat).map f).left.hom.app W u)).1.2), by
            let z₁ := (sheafPullbackEquiv pHat Z W
              (((Over.pullback pHat).map f).left.hom.app W u)).1.1
            have hw1 : (Ψhom.app W z₁).1 = Z.hom.hom.app W z₁ :=
              ConcreteCategory.congr_hom (CC := fun T : Type w => T)
                (congrArg (fun m => m.hom.app W) (Over.w Ψ)) z₁
            dsimp only
            rw [← (sheafPullbackEquiv pHat Z W
              (((Over.pullback pHat).map f).left.hom.app W u)).2, ← hw1, op_id, map_id_apply]⟩
          ⟨(𝟙 W.unop, (sheafPullbackEquiv pHat Z' W u).1.2), by
            have hw2 : (Ψhom.app W (f.left.hom.app W (sheafPullbackEquiv pHat Z' W u).1.1)).1 =
                Z.hom.hom.app W (f.left.hom.app W (sheafPullbackEquiv pHat Z' W u).1.1) :=
              ConcreteCategory.congr_hom (CC := fun T : Type w => T)
                (congrArg (fun m => m.hom.app W) (Over.w Ψ)) _
            have hwf : Z.hom.hom.app W (f.left.hom.app W (sheafPullbackEquiv pHat Z' W u).1.1) =
                Z'.hom.hom.app W (sheafPullbackEquiv pHat Z' W u).1.1 :=
              ConcreteCategory.congr_hom (CC := fun T : Type w => T)
                (congrArg (fun m => m.hom.app W) (Over.w f)) _
            dsimp only
            rw [← (sheafPullbackEquiv pHat Z' W u).2, ← hwf, ← hw2, op_id, map_id_apply]⟩
          (Prod.ext rfl hsnd)).symm
      homEquiv_naturality_right := fun {Z Y Y'} Φ k => by
        ext1; apply ObjectProperty.hom_ext; apply NatTrans.ext; funext W
        apply ConcreteCategory.hom_ext; intro z
        exact Sigma.ext rfl (heq_of_eq <| Subtype.ext <| by
          apply NatTrans.ext; funext W'; exact ConcreteCategory.hom_ext _ _ fun q => rfl) }

end SheafOverPi

section SliceEquiv

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C} [HasSheafify J (Type w)]

private def prodOverFunctor (U : C) :
    Sheaf J (Type w) ⥤ Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) where
  obj E := Over.mk (Limits.prod.snd : Limits.prod E _ ⟶ _)
  map f := Over.homMk (Limits.prod.map f (𝟙 _))
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

private def toSlicePresheaf (U : C)
    (G : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) : (Over U)ᵒᵖ ⥤ Type w where
  obj W := { g : G.left.obj.obj (op W.unop.left) //
    G.hom.hom.app (op W.unop.left) g =
      ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op W.unop.left) W.unop.hom }
  map {W₁ W₂} h := TypeCat.ofHom fun g =>
    ⟨G.left.obj.map h.unop.left.op g.1, by
      let ηU : yoneda.obj U ⟶ ((presheafToSheaf J (Type w)).obj (yoneda.obj U)).obj :=
        (sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)
      rw [natTrans_app_map G.hom.hom h.unop.left.op g.1, g.2]
      change ((presheafToSheaf J (Type w)).obj (yoneda.obj U)).obj.map h.unop.left.op
          (ηU.app (op W₁.unop.left) W₁.unop.hom) = ηU.app (op W₂.unop.left) W₂.unop.hom
      rw [← natTrans_app_map ηU h.unop.left.op W₁.unop.hom]
      exact congrArg (ηU.app (op W₂.unop.left)) (Over.w h.unop)⟩
  map_id W := ConcreteCategory.hom_ext _ _ fun g => Subtype.ext <|
    map_id_apply G.left.obj (op W.unop.left) g.1
  map_comp {W₁ W₂ W₃} h₁ h₂ := ConcreteCategory.hom_ext _ _ fun g => Subtype.ext <|
    map_comp_apply G.left.obj h₁.unop.left.op h₂.unop.left.op g.1

private lemma toSlicePresheaf_isSheaf (U : C)
    (G : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) :
    Presheaf.IsSheaf (J.over U) (toSlicePresheaf (J := J) U G) := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro W S hS t ht
  let S₀ : Sieve W.left := Sieve.overEquiv W S
  have hS₀ : S₀ ∈ J W.left := hS
  let t₀ : Presieve.FamilyOfElements G.left.obj S₀.arrows := fun Z f hf =>
    (t (Over.homMk f : Over.mk (f ≫ W.hom) ⟶ W) ((Sieve.overEquiv_iff S f).mp hf)).1
  have ht₀ : t₀.Compatible := by
    intro Z₁ Z₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
    let f₁' : Over.mk (f₁ ≫ W.hom) ⟶ W := Over.homMk f₁
    let f₂' : Over.mk (f₂ ≫ W.hom) ⟶ W := Over.homMk f₂
    let g₁' : Over.mk ((g₁ ≫ f₁) ≫ W.hom) ⟶ Over.mk (f₁ ≫ W.hom) :=
      Over.homMk g₁ (by simp [Category.assoc])
    let g₂' : Over.mk ((g₁ ≫ f₁) ≫ W.hom) ⟶ Over.mk (f₂ ≫ W.hom) :=
      Over.homMk g₂ (by simp [Category.assoc, hcomm])
    have hcomm' : g₁' ≫ f₁' = g₂' ≫ f₂' := by ext; exact hcomm
    exact congrArg Subtype.val
      (ht g₁' g₂' ((Sieve.overEquiv_iff S f₁).mp hf₁) ((Sieve.overEquiv_iff S f₂).mp hf₂) hcomm')
  obtain ⟨g, hg_amalg, hg_uniq⟩ :=
    ((isSheaf_iff_isSheaf_of_type J G.left.obj).mp G.left.property S₀ hS₀) t₀ ht₀
  have hg_over : G.hom.hom.app (op W.left) g =
      ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op W.left) W.hom := by
    have hUsh := (isSheaf_iff_isSheaf_of_type J
      ((presheafToSheaf J (Type w)).obj (yoneda.obj U)).obj).mp
      ((presheafToSheaf J (Type w)).obj (yoneda.obj U)).property S₀ hS₀
    apply hUsh.isSeparatedFor.ext
    intro Z f hf
    let ηU : yoneda.obj U ⟶ ((presheafToSheaf J (Type w)).obj (yoneda.obj U)).obj :=
      (sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)
    rw [← natTrans_app_map G.hom.hom f.op g]
    change G.hom.hom.app (op Z) (G.left.obj.map f.op g) =
      ((presheafToSheaf J (Type w)).obj (yoneda.obj U)).obj.map f.op (ηU.app (op W.left) W.hom)
    rw [← natTrans_app_map ηU f.op W.hom, hg_amalg f hf]
    exact (t (Over.homMk f : Over.mk (f ≫ W.hom) ⟶ W) ((Sieve.overEquiv_iff S f).mp hf)).2
  refine ⟨⟨g, hg_over⟩, ?_, ?_⟩
  · intro Z f hf
    apply Subtype.ext
    let eZ : Over.mk (f.left ≫ W.hom) ⟶ Z :=
      Over.homMk (𝟙 Z.left) (by simp)
    have hcomm : eZ ≫ f = (Over.homMk f.left : Over.mk (f.left ≫ W.hom) ⟶ W) := by
      ext; simp [eZ]
    have hf₀ : S₀.arrows f.left := by
      rw [Sieve.overEquiv_iff, ← hcomm]
      exact S.downward_closed hf _
    have ham := hg_amalg f.left hf₀
    dsimp only [t₀] at ham
    have ht_eq := ht eZ (𝟙 (Over.mk (f.left ≫ W.hom))) hf ((Sieve.overEquiv_iff S f.left).mp hf₀)
      (by simpa using hcomm)
    have h1 := congrArg Subtype.val ht_eq
    change G.left.obj.map (𝟙 (op Z.left)) (t f hf).1 =
      G.left.obj.map (𝟙 (op Z.left)) (t (Over.homMk f.left : Over.mk (f.left ≫ W.hom) ⟶ W) _).1 at h1
    rw [map_id_apply, map_id_apply] at h1
    exact ham.trans h1.symm
  · intro y hy
    apply Subtype.ext
    apply hg_uniq y.1
    intro Z f hf
    exact congrArg Subtype.val (hy (Over.homMk f : Over.mk (f ≫ W.hom) ⟶ W) ((Sieve.overEquiv_iff S f).mp hf))

private def toSliceFunctor (U : C) :
    Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) ⥤ Sheaf (J.over U) (Type w) where
  obj G := ⟨toSlicePresheaf (J := J) U G, toSlicePresheaf_isSheaf (J := J) U G⟩
  map {G₁ G₂} k := ObjectProperty.homMk
    ({ app := fun W => TypeCat.ofHom fun g =>
        ⟨k.left.hom.app (op W.unop.left) g.1, by
          have hw := ConcreteCategory.congr_hom (CC := fun T : Type w => T)
            (congrArg (fun m => m.hom.app (op W.unop.left)) (Over.w k)) g.1
          exact hw.trans g.2⟩
       naturality := fun {W₁ W₂} h => ConcreteCategory.hom_ext _ _ fun g => Subtype.ext <|
        natTrans_app_map k.left.hom h.unop.left.op g.1 } :
      toSlicePresheaf (J := J) U G₁ ⟶ toSlicePresheaf (J := J) U G₂)
  map_id _ := by ext _ _; rfl
  map_comp _ _ := by ext _ _; rfl

private def fromSliceFunctor (U : C) :
    Sheaf (J.over U) (Type w) ⥤ Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) where
  obj F := Over.mk ((presheafToSheaf J (Type w)).map
    ((TauCeti.overYonedaEquivPresheafOver U).inverse.obj F.obj).hom)
  map {F G} f :=
    Over.homMk ((presheafToSheaf J (Type w)).map
      ((TauCeti.overYonedaEquivPresheafOver U).inverse.map f.hom).left)
      (by
        change (presheafToSheaf J (Type w)).map _ ≫ (presheafToSheaf J (Type w)).map _ = _
        rw [← (presheafToSheaf J (Type w)).map_comp]
        exact congrArg ((presheafToSheaf J (Type w)).map)
          (Over.w ((TauCeti.overYonedaEquivPresheafOver U).inverse.map f.hom)))
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

private def overYonedaIsoToSlice (U : C)
    (G : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) :
    (TauCeti.overYonedaEquivPresheafOver U).functor.obj
        ((Over.pullback ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U))).obj
          (Over.mk G.hom.hom)) ≅
      ((toSliceFunctor (J := J) U).obj G).obj := by
  let ηU : yoneda.obj U ⟶ ((presheafToSheaf J (Type w)).obj (yoneda.obj U)).obj :=
    toSheafify J (yoneda.obj U)
  let pb : Over (yoneda.obj U) := (Over.pullback ηU).obj (Over.mk G.hom.hom)
  let pbEquiv (W : Cᵒᵖ) :
      pb.left.obj W ≃ { q : G.left.obj.obj W × (yoneda.obj U).obj W //
        G.hom.hom.app W q.1 = ηU.app W q.2 } :=
    let F : (Cᵒᵖ ⥤ Type w) ⥤ Type w := (evaluation _ _).obj W
    typePullbackEquiv F (isLimitOfPreserves F (pullbackIsPullback G.hom.hom ηU))
  have hyon : ∀ (W : (Over U)ᵒᵖ),
      yonedaEquiv (unop ((Yoneda.fullyFaithful.overEquivCostructuredArrow U).op.symm.inverse.obj W)).hom =
        W.unop.hom := fun W => by
    change yonedaEquiv (yoneda.map W.unop.hom) = W.unop.hom
    exact yonedaEquiv_yoneda_map W.unop.hom
  refine NatIso.ofComponents (fun W => Equiv.toIso
    { toFun := fun x =>
        ⟨(pbEquiv (op W.unop.left) x.1).1.1, by
          have h1 := (pbEquiv (op W.unop.left) x.1).2
          have h2 : (pbEquiv (op W.unop.left) x.1).1.2 = W.unop.hom :=
            x.2.app.trans (hyon W)
          exact h1.trans (congrArg (ηU.app (op W.unop.left)) h2)⟩
      invFun := fun y =>
        ⟨(pbEquiv (op W.unop.left)).symm ⟨(y.1, W.unop.hom), y.2⟩,
          ⟨by
            rw [hyon W]
            exact congrArg (fun z => z.1.2)
              (Equiv.apply_symm_apply (pbEquiv (op W.unop.left)) ⟨(y.1, W.unop.hom), y.2⟩)⟩⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply (pbEquiv (op W.unop.left)).injective
        rw [Equiv.apply_symm_apply]
        apply Subtype.ext
        have h2 : (pbEquiv (op W.unop.left) x.1).1.2 = W.unop.hom :=
          x.2.app.trans (hyon W)
        exact Prod.ext rfl h2.symm
      right_inv := fun y => Subtype.ext <|
        congrArg (fun z => z.1.1)
          (Equiv.apply_symm_apply (pbEquiv (op W.unop.left)) ⟨(y.1, W.unop.hom), y.2⟩) })
    (fun {W₁ W₂} h => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext <|
      natTrans_app_map (pullback.fst (f := G.hom.hom) (g := ηU)) h.unop.left.op x.1)

private def fromToSliceToFun (U : C) {F : Sheaf (J.over U) (Type w)}
    {G : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))}
    (Φ : (fromSliceFunctor (J := J) U).obj F ⟶ G) :
    F ⟶ (toSliceFunctor (J := J) U).obj G :=
  let ηU : yoneda.obj U ⟶ ((presheafToSheaf J (Type w)).obj (yoneda.obj U)).obj :=
    toSheafify J (yoneda.obj U)
  let eqP := TauCeti.overYonedaEquivPresheafOver U
  let pF := eqP.inverse.obj F.obj
  let φL : (presheafToSheaf J (Type w)).obj pF.left ⟶ G.left := Φ.left
  let hpre : pF.left ⟶ G.left.obj :=
    ((sheafificationAdjunction J (Type w)).homEquiv pF.left G.left) φL
  have hcomm : hpre ≫ G.hom.hom = pF.hom ≫ ηU := by
    have h1 : hpre ≫ G.hom.hom =
        ((sheafificationAdjunction J (Type w)).homEquiv pF.left
          ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) (φL ≫ G.hom) :=
      ((sheafificationAdjunction J (Type w)).homEquiv_naturality_right φL G.hom).symm
    have hΦ : φL ≫ G.hom = (presheafToSheaf J (Type w)).map pF.hom := Over.w Φ
    rw [h1, hΦ]
    change (sheafificationAdjunction J (Type w)).unit.app pF.left ≫
        ((presheafToSheaf J (Type w)).map pF.hom).hom = pF.hom ≫ ηU
    exact ((sheafificationAdjunction J (Type w)).unit.naturality pF.hom).symm
  let lift : pF ⟶ (Over.pullback ηU).obj (Over.mk G.hom.hom) :=
    Over.homMk (pullback.lift hpre pF.hom hcomm) (pullback.lift_snd hpre pF.hom hcomm)
  ObjectProperty.homMk
    (eqP.counitIso.inv.app F.obj ≫ eqP.functor.map lift ≫ (overYonedaIsoToSlice U G).hom)

private def fromToSliceInvFun (U : C) {F : Sheaf (J.over U) (Type w)}
    {G : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))}
    (Ψ : F ⟶ (toSliceFunctor (J := J) U).obj G) :
    (fromSliceFunctor (J := J) U).obj F ⟶ G :=
  let ηU : yoneda.obj U ⟶ ((presheafToSheaf J (Type w)).obj (yoneda.obj U)).obj :=
    toSheafify J (yoneda.obj U)
  let eqP := TauCeti.overYonedaEquivPresheafOver U
  let pF := eqP.inverse.obj F.obj
  let lift : pF ⟶ (Over.pullback ηU).obj (Over.mk G.hom.hom) :=
    eqP.inverse.map (Ψ.hom ≫ (overYonedaIsoToSlice U G).inv) ≫
      eqP.unitIso.inv.app ((Over.pullback ηU).obj (Over.mk G.hom.hom))
  let hpre : pF.left ⟶ G.left.obj := lift.left ≫ pullback.fst (f := G.hom.hom) (g := ηU)
  Over.homMk
    (((sheafificationAdjunction J (Type w)).homEquiv pF.left G.left).symm hpre)
    (by
      change (((sheafificationAdjunction J (Type w)).homEquiv pF.left G.left).symm hpre) ≫ G.hom =
        (presheafToSheaf J (Type w)).map pF.hom
      apply ((sheafificationAdjunction J (Type w)).homEquiv pF.left _).injective
      rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
      calc hpre ≫ G.hom.hom
          = lift.left ≫ (pullback.fst (f := G.hom.hom) (g := ηU) ≫ G.hom.hom) := by
              simp [hpre, Category.assoc]
        _ = lift.left ≫ (pullback.snd (f := G.hom.hom) (g := ηU) ≫ ηU) := by
              rw [pullback.condition]
        _ = pF.hom ≫ ηU := by
            rw [← Category.assoc]
            exact congrArg (· ≫ ηU) (Over.w lift)
        _ = (sheafificationAdjunction J (Type w)).unit.app pF.left ≫
              ((presheafToSheaf J (Type w)).map pF.hom).hom :=
            (sheafificationAdjunction J (Type w)).unit.naturality pF.hom
        _ = ((sheafificationAdjunction J (Type w)).homEquiv pF.left _)
              ((presheafToSheaf J (Type w)).map pF.hom) :=
            ((sheafificationAdjunction J (Type w)).homEquiv_unit pF.left _ _).symm)

private lemma fromToSlice_left_inv (U : C) {F : Sheaf (J.over U) (Type w)}
    {G : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))}
    (Φ : (fromSliceFunctor (J := J) U).obj F ⟶ G) :
    fromToSliceInvFun (J := J) U (fromToSliceToFun (J := J) U Φ) = Φ := by
  let ηU : yoneda.obj U ⟶ ((presheafToSheaf J (Type w)).obj (yoneda.obj U)).obj :=
    toSheafify J (yoneda.obj U)
  let eqP := TauCeti.overYonedaEquivPresheafOver U
  let pF := eqP.inverse.obj F.obj
  let φL : (presheafToSheaf J (Type w)).obj pF.left ⟶ G.left := Φ.left
  ext1
  apply ((sheafificationAdjunction J (Type w)).homEquiv pF.left G.left).injective
  change ((sheafificationAdjunction J (Type w)).homEquiv pF.left G.left)
    (((sheafificationAdjunction J (Type w)).homEquiv pF.left G.left).symm _) = _
  rw [Equiv.apply_symm_apply]
  have hcomm : ((sheafificationAdjunction J (Type w)).homEquiv pF.left G.left) φL ≫ G.hom.hom =
      pF.hom ≫ ηU := by
    have h1 : ((sheafificationAdjunction J (Type w)).homEquiv pF.left G.left) φL ≫ G.hom.hom =
        ((sheafificationAdjunction J (Type w)).homEquiv pF.left
          ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) (φL ≫ G.hom) :=
      ((sheafificationAdjunction J (Type w)).homEquiv_naturality_right φL G.hom).symm
    have hΦ : φL ≫ G.hom = (presheafToSheaf J (Type w)).map pF.hom := Over.w Φ
    rw [h1, hΦ]
    exact ((sheafificationAdjunction J (Type w)).unit.naturality pF.hom).symm
  let lift : pF ⟶ (Over.pullback ηU).obj (Over.mk G.hom.hom) :=
    Over.homMk (pullback.lift (((sheafificationAdjunction J (Type w)).homEquiv pF.left G.left) φL)
      pF.hom hcomm) (pullback.lift_snd _ _ hcomm)
  have htri : eqP.inverse.map (eqP.counitIso.inv.app F.obj) ≫ eqP.unitIso.inv.app pF = 𝟙 pF := by
    have h0 : eqP.unitIso.hom.app pF ≫ eqP.inverse.map (eqP.counitIso.hom.app F.obj) = 𝟙 pF :=
      eqP.toAdjunction.right_triangle_components F.obj
    calc eqP.inverse.map (eqP.counitIso.inv.app F.obj) ≫ eqP.unitIso.inv.app pF
        = 𝟙 pF ≫ eqP.inverse.map (eqP.counitIso.inv.app F.obj) ≫ eqP.unitIso.inv.app pF := by
            rw [Category.id_comp]
      _ = (eqP.unitIso.hom.app pF ≫ eqP.inverse.map (eqP.counitIso.hom.app F.obj)) ≫
            eqP.inverse.map (eqP.counitIso.inv.app F.obj) ≫ eqP.unitIso.inv.app pF := by rw [h0]
      _ = eqP.unitIso.hom.app pF ≫
            (eqP.inverse.map (eqP.counitIso.hom.app F.obj) ≫
              eqP.inverse.map (eqP.counitIso.inv.app F.obj)) ≫ eqP.unitIso.inv.app pF := by
            simp only [Category.assoc]
      _ = eqP.unitIso.hom.app pF ≫ eqP.unitIso.inv.app pF := by
            rw [← eqP.inverse.map_comp, Iso.hom_inv_id_app]
            have hid : eqP.inverse.map (𝟙 ((eqP.inverse ⋙ eqP.functor).obj F.obj)) = 𝟙 _ :=
              eqP.inverse.map_id _
            have hid2 : 𝟙 (eqP.inverse.obj ((eqP.inverse ⋙ eqP.functor).obj F.obj)) ≫
                eqP.unitIso.inv.app pF = eqP.unitIso.inv.app pF :=
              Category.id_comp _
            rw [hid, hid2]
      _ = 𝟙 pF := eqP.unitIso.hom_inv_id_app pF
  have h1 : eqP.inverse.map ((eqP.counitIso.inv.app F.obj ≫
      eqP.functor.map lift ≫ (overYonedaIsoToSlice U G).hom) ≫
      (overYonedaIsoToSlice U G).inv) ≫ eqP.unitIso.inv.app _ = lift := by
    rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      eqP.inverse.map_comp, Category.assoc]
    have hnat := eqP.unitIso.inv.naturality lift
    dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map] at hnat
    rw [hnat, ← Category.assoc, htri]
    exact Category.id_comp lift
  change (eqP.inverse.map ((eqP.counitIso.inv.app F.obj ≫
      eqP.functor.map lift ≫ (overYonedaIsoToSlice U G).hom) ≫
      (overYonedaIsoToSlice U G).inv) ≫ eqP.unitIso.inv.app _).left ≫
      pullback.fst (f := G.hom.hom) (g := ηU) = _
  rw [h1]
  exact pullback.lift_fst _ _ hcomm

private lemma fromToSlice_right_inv (U : C) {F : Sheaf (J.over U) (Type w)}
    {G : Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U))}
    (Ψ : F ⟶ (toSliceFunctor (J := J) U).obj G) :
    fromToSliceToFun (J := J) U (fromToSliceInvFun (J := J) U Ψ) = Ψ := by
  let ηU : yoneda.obj U ⟶ ((presheafToSheaf J (Type w)).obj (yoneda.obj U)).obj :=
    toSheafify J (yoneda.obj U)
  let eqP := TauCeti.overYonedaEquivPresheafOver U
  let pF := eqP.inverse.obj F.obj
  let lift : pF ⟶ (Over.pullback ηU).obj (Over.mk G.hom.hom) :=
    eqP.inverse.map (Ψ.hom ≫ (overYonedaIsoToSlice U G).inv) ≫
      eqP.unitIso.inv.app ((Over.pullback ηU).obj (Over.mk G.hom.hom))
  let ψL : (presheafToSheaf J (Type w)).obj pF.left ⟶ G.left :=
    (fromToSliceInvFun (J := J) U Ψ).left
  ext1
  have hlift : ∀ hcomm, Over.homMk (pullback.lift
      (((sheafificationAdjunction J (Type w)).homEquiv pF.left G.left) ψL)
      pF.hom hcomm) (pullback.lift_snd _ _ hcomm) = lift := by
    intro hcomm
    ext1
    apply pullback.hom_ext
    · dsimp only [Over.homMk_left, Over.mk_hom]
      rw [pullback.lift_fst]
      change ((sheafificationAdjunction J (Type w)).homEquiv pF.left G.left)
        (((sheafificationAdjunction J (Type w)).homEquiv pF.left G.left).symm
          (lift.left ≫ pullback.fst (f := G.hom.hom) (g := ηU))) = _
      exact Equiv.apply_symm_apply _ _
    · dsimp only [Over.homMk_left, Over.mk_hom]
      rw [pullback.lift_snd]
      exact (Over.w lift).symm
  change eqP.counitIso.inv.app F.obj ≫
    eqP.functor.map (Over.homMk (pullback.lift
      (((sheafificationAdjunction J (Type w)).homEquiv pF.left G.left) ψL)
      pF.hom _) (pullback.lift_snd _ _ _)) ≫
    (overYonedaIsoToSlice U G).hom = Ψ.hom
  rw [hlift _]
  dsimp only [lift]
  rw [eqP.functor.map_comp, Category.assoc]
  have hnat := eqP.counitIso.inv.naturality (Ψ.hom ≫ (overYonedaIsoToSlice U G).inv)
  dsimp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map] at hnat
  have htri : eqP.counitIso.inv.app (eqP.functor.obj ((Over.pullback ηU).obj (Over.mk G.hom.hom))) ≫
      eqP.functor.map (eqP.unitIso.inv.app ((Over.pullback ηU).obj (Over.mk G.hom.hom))) = 𝟙 _ := by
    let X := (Over.pullback ηU).obj (Over.mk G.hom.hom)
    have h0 : eqP.functor.map (eqP.unitIso.hom.app X) ≫ eqP.counitIso.hom.app (eqP.functor.obj X) =
        𝟙 (eqP.functor.obj X) :=
      eqP.toAdjunction.left_triangle_components X
    calc eqP.counitIso.inv.app (eqP.functor.obj X) ≫ eqP.functor.map (eqP.unitIso.inv.app X)
        = eqP.counitIso.inv.app (eqP.functor.obj X) ≫
            eqP.functor.map (eqP.unitIso.inv.app X) ≫ 𝟙 (eqP.functor.obj X) := by simp
      _ = eqP.counitIso.inv.app (eqP.functor.obj X) ≫
            eqP.functor.map (eqP.unitIso.inv.app X) ≫
            eqP.functor.map (eqP.unitIso.hom.app X) ≫ eqP.counitIso.hom.app (eqP.functor.obj X) := by rw [h0]
      _ = eqP.counitIso.inv.app (eqP.functor.obj X) ≫
            (eqP.functor.map (eqP.unitIso.inv.app X) ≫ eqP.functor.map (eqP.unitIso.hom.app X)) ≫
            eqP.counitIso.hom.app (eqP.functor.obj X) := by simp only [Category.assoc]
      _ = eqP.counitIso.inv.app (eqP.functor.obj X) ≫ eqP.counitIso.hom.app (eqP.functor.obj X) := by
            rw [← eqP.functor.map_comp, Iso.inv_hom_id_app]
            simp
      _ = 𝟙 _ := eqP.counitIso.inv_hom_id_app (eqP.functor.obj X)
  rw [← Category.assoc, ← hnat, Category.assoc, Category.assoc,
    ← Category.assoc (eqP.counitIso.inv.app _), htri, Category.id_comp,
    Iso.inv_hom_id, Category.comp_id]

private def fromToSliceAdj (U : C) :
    fromSliceFunctor (J := J) U ⊣ toSliceFunctor (J := J) U := by
  let ηU : yoneda.obj U ⟶ ((presheafToSheaf J (Type w)).obj (yoneda.obj U)).obj :=
    toSheafify J (yoneda.obj U)
  let eqP := TauCeti.overYonedaEquivPresheafOver U
  refine Adjunction.mkOfHomEquiv
    { homEquiv := fun F G =>
        { toFun := fromToSliceToFun (J := J) U
          invFun := fromToSliceInvFun (J := J) U
          left_inv := fromToSlice_left_inv (J := J) U
          right_inv := fromToSlice_right_inv (J := J) U }
      homEquiv_naturality_left_symm := fun {F' F G} f Ψ => by
        ext1
        apply ((sheafificationAdjunction J (Type w)).homEquiv _ G.left).injective
        change ((sheafificationAdjunction J (Type w)).homEquiv _ G.left)
          (((sheafificationAdjunction J (Type w)).homEquiv _ G.left).symm _) =
          ((sheafificationAdjunction J (Type w)).homEquiv _ G.left)
            ((presheafToSheaf J (Type w)).map (eqP.inverse.map f.hom).left ≫
              ((sheafificationAdjunction J (Type w)).homEquiv _ G.left).symm _)
        rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        change ((eqP.inverse.map ((f.hom ≫ Ψ.hom) ≫ (overYonedaIsoToSlice U G).inv) ≫ _).left ≫ _) = _
        simp only [Functor.map_comp, Category.assoc, Over.comp_left]
        rfl
      homEquiv_naturality_right := fun {F G G'} Φ k => by
        ext1
        let pF := eqP.inverse.obj F.obj
        let φL : (presheafToSheaf J (Type w)).obj pF.left ⟶ G.left := Φ.left
        have hsq : ∀ (hcomm₁ hcomm₂),
            eqP.functor.map (Over.homMk (pullback.lift
              (((sheafificationAdjunction J (Type w)).homEquiv pF.left G'.left) (φL ≫ k.left))
              pF.hom hcomm₁) (pullback.lift_snd _ _ hcomm₁)) ≫ (overYonedaIsoToSlice U G').hom =
            eqP.functor.map (Over.homMk (pullback.lift
              (((sheafificationAdjunction J (Type w)).homEquiv pF.left G.left) φL)
              pF.hom hcomm₂) (pullback.lift_snd _ _ hcomm₂)) ≫ (overYonedaIsoToSlice U G).hom ≫
              ((toSliceFunctor (J := J) U).map k).hom := by
          intro hcomm₁ hcomm₂
          let k' : Over.mk G.hom.hom ⟶ Over.mk G'.hom.hom :=
            Over.homMk k.left.hom (congrArg (fun m => m.hom) (Over.w k))
          have hmap : Over.homMk (pullback.lift
              (((sheafificationAdjunction J (Type w)).homEquiv pF.left G'.left) (φL ≫ k.left))
              pF.hom hcomm₁) (pullback.lift_snd _ _ hcomm₁) =
              Over.homMk (pullback.lift
                (((sheafificationAdjunction J (Type w)).homEquiv pF.left G.left) φL)
                pF.hom hcomm₂) (pullback.lift_snd _ _ hcomm₂) ≫
              (Over.pullback ηU).map k' := by
            ext1
            apply pullback.hom_ext
            · simp only [Over.comp_left, Over.homMk_left, Over.mk_hom, Category.assoc]
              have hk1 : ((Over.pullback ηU).map k').left ≫ pullback.fst (f := G'.hom.hom) (g := ηU) =
                  pullback.fst (f := G.hom.hom) (g := ηU) ≫ k.left.hom := pullback.lift_fst _ _ _
              rw [hk1, pullback.lift_fst, pullback.lift_fst_assoc]
              exact (sheafificationAdjunction J (Type w)).homEquiv_naturality_right φL k.left
            · simp only [Over.comp_left, Over.homMk_left, Over.mk_hom, Category.assoc]
              have hk2 : ((Over.pullback ηU).map k').left ≫ pullback.snd (f := G'.hom.hom) (g := ηU) =
                  pullback.snd (f := G.hom.hom) (g := ηU) := pullback.lift_snd _ _ _
              rw [hk2, pullback.lift_snd, pullback.lift_snd]
          rw [hmap, eqP.functor.map_comp, Category.assoc]
          congr 1
          apply NatTrans.ext; funext W; apply ConcreteCategory.hom_ext; intro x
          apply Subtype.ext
          have h1 : ((Over.pullback ηU).map k').left ≫
              pullback.fst (f := G'.hom.hom) (g := ηU) =
              pullback.fst (f := G.hom.hom) (g := ηU) ≫ k'.left :=
            pullback.lift_fst _ _ _
          exact ConcreteCategory.congr_hom (CC := fun T : Type w => T)
            (congrArg (fun m => m.app (op W.unop.left)) h1) x.1
        change eqP.counitIso.inv.app F.obj ≫
            eqP.functor.map (Over.homMk (pullback.lift
              (((sheafificationAdjunction J (Type w)).homEquiv pF.left G'.left) (φL ≫ k.left))
              pF.hom _) (pullback.lift_snd _ _ _)) ≫ (overYonedaIsoToSlice U G').hom =
          (eqP.counitIso.inv.app F.obj ≫
            eqP.functor.map (Over.homMk (pullback.lift
              (((sheafificationAdjunction J (Type w)).homEquiv pF.left G.left) φL)
              pF.hom _) (pullback.lift_snd _ _ _)) ≫ (overYonedaIsoToSlice U G).hom) ≫
            ((toSliceFunctor (J := J) U).map k).hom
        rw [Category.assoc, Category.assoc]
        exact congrArg (eqP.counitIso.inv.app F.obj ≫ ·) (hsq _ _) }

private lemma fromToSliceAdj_isIso_counit (U : C) :
    IsIso (fromToSliceAdj (J := J) U).counit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro G
  let ηU := (sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)
  let eqP := TauCeti.overYonedaEquivPresheafOver U
  have hLeft : IsIso ((fromToSliceAdj (J := J) U).counit.app G).left := by
    let pG := eqP.inverse.obj ((toSliceFunctor (J := J) U).obj G).obj
    let pb := (Over.pullback ηU).obj (Over.mk G.hom.hom)
    let ePb : pG ≅ pb :=
      eqP.inverse.mapIso (overYonedaIsoToSlice U G).symm ≪≫ eqP.unitIso.symm.app pb
    have hcounit : ((fromToSliceAdj (J := J) U).counit.app G).left =
        (presheafToSheaf J (Type w)).map ePb.hom.left ≫
        (presheafToSheaf J (Type w)).map (pullback.fst (f := G.hom.hom) (g := ηU)) ≫
        (sheafificationAdjunction J (Type w)).counit.app G.left := by
      apply ((sheafificationAdjunction J (Type w)).homEquiv pG.left G.left).injective
      have hc0 : (fromToSliceAdj (J := J) U).counit.app G =
          ((fromToSliceAdj (J := J) U).homEquiv ((toSliceFunctor (J := J) U).obj G) G).symm
            (𝟙 ((toSliceFunctor (J := J) U).obj G)) := by
        rw [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp]
      have hc1 : (((fromToSliceAdj (J := J) U).homEquiv ((toSliceFunctor (J := J) U).obj G) G).symm
          (𝟙 ((toSliceFunctor (J := J) U).obj G))).left =
          ((sheafificationAdjunction J (Type w)).homEquiv pG.left G.left).symm
            (ePb.hom.left ≫ pullback.fst (f := G.hom.hom) (g := ηU)) := by
        have hhe : (((fromToSliceAdj (J := J) U).homEquiv ((toSliceFunctor (J := J) U).obj G) G).symm
            (𝟙 ((toSliceFunctor (J := J) U).obj G))) =
            fromToSliceInvFun (J := J) U (𝟙 ((toSliceFunctor (J := J) U).obj G)) := by
          dsimp only [fromToSliceAdj]
          rw [Adjunction.mkOfHomEquiv_homEquiv]
          rfl
        rw [hhe]
        exact congrArg (fun m =>
          ((sheafificationAdjunction J (Type w)).homEquiv pG.left G.left).symm
            ((eqP.inverse.map m ≫ eqP.unitIso.inv.app pb).left ≫ pullback.fst (f := G.hom.hom) (g := ηU)))
          (Category.id_comp (overYonedaIsoToSlice U G).inv)
      rw [hc0, hc1, Equiv.apply_symm_apply, Adjunction.homEquiv_unit]
      have hnat := (sheafificationAdjunction J (Type w)).unit.naturality
        (ePb.hom.left ≫ pullback.fst (f := G.hom.hom) (g := ηU))
      have htri := (sheafificationAdjunction J (Type w)).right_triangle_components G.left
      have hcomp : (sheafToPresheaf J (Type w)).map
            ((presheafToSheaf J (Type w)).map ePb.hom.left ≫
            (presheafToSheaf J (Type w)).map (pullback.fst (f := G.hom.hom) (g := ηU)) ≫
            (sheafificationAdjunction J (Type w)).counit.app G.left) =
          (presheafToSheaf J (Type w) ⋙ sheafToPresheaf J (Type w)).map
            (ePb.hom.left ≫ pullback.fst (f := G.hom.hom) (g := ηU)) ≫
          (sheafToPresheaf J (Type w)).map ((sheafificationAdjunction J (Type w)).counit.app G.left) := by
        simp [Functor.map_comp, Category.assoc]
      have htri' : (sheafificationAdjunction J (Type w)).unit.app G.left.obj ≫
          (sheafToPresheaf J (Type w)).map ((sheafificationAdjunction J (Type w)).counit.app G.left) =
          𝟙 G.left.obj := htri
      rw [hcomp, ← Category.assoc, ← hnat, Category.assoc, htri']
      dsimp only [Functor.id_map]
      exact (Category.comp_id _).symm
    rw [hcounit]
    have hIso1 : IsIso ((presheafToSheaf J (Type w)).map ePb.hom.left) := inferInstance
    have hIso2 : IsIso ((sheafificationAdjunction J (Type w)).counit.app G.left) := inferInstance
    have hIso3 : IsIso ((presheafToSheaf J (Type w)).map (pullback.fst (f := G.hom.hom) (g := ηU))) := by
      let L := presheafToSheaf J (Type w)
      have hlim : IsLimit (L.mapCone
          (PullbackCone.mk (pullback.fst (f := G.hom.hom) (g := ηU))
            (pullback.snd (f := G.hom.hom) (g := ηU)) pullback.condition)) :=
        isLimitOfPreserves L (pullbackIsPullback G.hom.hom ηU)
      have : IsIso (L.map ηU) := by
        have htri := (sheafificationAdjunction J (Type w)).left_triangle_components (yoneda.obj U)
        have : IsIso ((sheafificationAdjunction J (Type w)).counit.app
            (L.obj (yoneda.obj U))) := inferInstance
        have : IsIso (L.map ηU ≫ (sheafificationAdjunction J (Type w)).counit.app
            (L.obj (yoneda.obj U))) := by
          rw [htri]; exact inferInstanceAs (IsIso (𝟙 _))
        exact IsIso.of_isIso_comp_right _ ((sheafificationAdjunction J (Type w)).counit.app _)
      let invMap : L.obj G.left.obj ⟶ L.obj (pullback G.hom.hom ηU) :=
        hlim.lift
          { pt := L.obj G.left.obj
            π :=
              { app := fun j => match j with
                  | WalkingCospan.left => 𝟙 (L.obj G.left.obj)
                  | WalkingCospan.right => L.map G.hom.hom ≫ inv (L.map ηU)
                  | WalkingCospan.one => L.map G.hom.hom
                naturality := fun i j e => by
                  cases e with
                  | id _ => simp
                  | term j0 =>
                    cases j0 with
                    | left => simp
                    | right => simp [Category.assoc] } }
      refine ⟨invMap, ?_, ?_⟩
      · apply hlim.hom_ext
        intro j
        rcases j with _ | _ | _
        · have h1 : invMap ≫ L.map (pullback.fst G.hom.hom ηU) = 𝟙 _ :=
            hlim.fac _ WalkingCospan.left
          have h2 : (L.mapCone (PullbackCone.mk (pullback.fst G.hom.hom ηU)
              (pullback.snd G.hom.hom ηU) pullback.condition)).π.app WalkingCospan.one =
              L.map (pullback.fst G.hom.hom ηU) ≫ L.map G.hom.hom := by
            change L.map (pullback.fst G.hom.hom ηU ≫ G.hom.hom) = _
            exact L.map_comp _ _
          rw [h2, ← Category.assoc]
          have h3 : (L.map (pullback.fst G.hom.hom ηU) ≫ invMap) ≫ L.map (pullback.fst G.hom.hom ηU) =
              L.map (pullback.fst G.hom.hom ηU) := by
            rw [Category.assoc, h1, Category.comp_id]
          rw [h3, Category.id_comp]
        · have h1 : invMap ≫ L.map (pullback.fst G.hom.hom ηU) = 𝟙 _ :=
            hlim.fac _ WalkingCospan.left
          change (L.map (pullback.fst G.hom.hom ηU) ≫ invMap) ≫
            L.map (pullback.fst G.hom.hom ηU) = 𝟙 _ ≫ L.map (pullback.fst G.hom.hom ηU)
          rw [Category.assoc, h1, Category.comp_id, Category.id_comp]
        · have h2 : invMap ≫ L.map (pullback.snd G.hom.hom ηU) = L.map G.hom.hom ≫ inv (L.map ηU) :=
            hlim.fac _ WalkingCospan.right
          change (L.map (pullback.fst G.hom.hom ηU) ≫ invMap) ≫
            L.map (pullback.snd G.hom.hom ηU) = 𝟙 _ ≫ L.map (pullback.snd G.hom.hom ηU)
          rw [Category.assoc, h2, ← Category.assoc, ← L.map_comp, pullback.condition,
            L.map_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
      · exact hlim.fac _ WalkingCospan.left
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hIso1 (@IsIso.comp_isIso _ _ _ _ _ _ _ hIso3 hIso2)
  exact @isIso_of_reflects_iso _ _ _ _ _ _ ((fromToSliceAdj (J := J) U).counit.app G)
    (Over.forget _) hLeft _

private lemma fromToSliceAdj_isIso_unit (U : C) :
    IsIso (fromToSliceAdj (J := J) U).unit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro F
  let ηU := (sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)
  let eqP := TauCeti.overYonedaEquivPresheafOver U
  let pF := eqP.inverse.obj F.obj
  let ηP := (sheafificationAdjunction J (Type w)).unit.app pF.left
  let u := (fromToSliceAdj (J := J) U).unit.app F
  have hu_app : ∀ (W : (Over U)ᵒᵖ) (x : F.obj.obj W),
      (u.hom.app W x).1 = ηP.app (op W.unop.left) ((eqP.counitIso.inv.app F.obj).app W x).1 := by
    intro W x
    change (pullback.fst (f := ((presheafToSheaf J (Type w)).map pF.hom).hom) (g := ηU)).app (op W.unop.left)
      ((pullback.lift ηP pF.hom _).app (op W.unop.left)
        ((eqP.counitIso.inv.app F.obj).app W x).1) = _
    exact ConcreteCategory.congr_hom (CC := fun T : Type w => T)
      (congrArg (fun m => m.app (op W.unop.left))
        (pullback.lift_fst (f := ((presheafToSheaf J (Type w)).map pF.hom).hom) (g := ηU) ηP pF.hom _))
      ((eqP.counitIso.inv.app F.obj).app W x).1
  have hinj : ∀ (W : (Over U)ᵒᵖ), Function.Injective (u.hom.app W) := by
    intro W x₁ x₂ hEq
    have hηP_inj : Presheaf.IsLocallyInjective J ηP := (J.W_toSheafify pF.left).isLocallyInjective
    have heq1 : ηP.app (op W.unop.left) ((eqP.counitIso.inv.app F.obj).app W x₁).1 =
        ηP.app (op W.unop.left) ((eqP.counitIso.inv.app F.obj).app W x₂).1 := by
      rw [← hu_app W x₁, ← hu_app W x₂, hEq]
    have hcov := hηP_inj.equalizerSieve_mem _ _ heq1
    have hFsep := ((isSheaf_iff_isSheaf_of_type (J.over U) F.obj).mp F.property
      ((Sieve.overEquiv W.unop).symm
        (Presheaf.equalizerSieve (F := pF.left) (X := op W.unop.left)
          ((eqP.counitIso.inv.app F.obj).app W x₁).1
          ((eqP.counitIso.inv.app F.obj).app W x₂).1))
      (by
        change Sieve.overEquiv W.unop ((Sieve.overEquiv W.unop).symm _) ∈ J W.unop.left
        rw [OrderIso.apply_symm_apply]; exact hcov)).isSeparatedFor
    apply hFsep.ext
    intro Z g hg
    have hg' : pF.left.map g.left.op ((eqP.counitIso.inv.app F.obj).app W x₁).1 =
        pF.left.map g.left.op ((eqP.counitIso.inv.app F.obj).app W x₂).1 :=
      (Sieve.overEquiv_symm_iff _ g).mp hg
    have hnat₁ := natTrans_app_map (eqP.counitIso.inv.app F.obj) g.op x₁
    have hnat₂ := natTrans_app_map (eqP.counitIso.inv.app F.obj) g.op x₂
    have hsub : (eqP.counitIso.inv.app F.obj).app (op Z) (F.obj.map g.op x₁) =
        (eqP.counitIso.inv.app F.obj).app (op Z) (F.obj.map g.op x₂) := by
      apply Subtype.ext
      exact (congrArg Subtype.val hnat₁).trans (hg'.trans (congrArg Subtype.val hnat₂).symm)
    have hbij := congrArg (fun m => (eqP.counitIso.hom.app F.obj).app (op Z) m) hsub
    have h1 := ConcreteCategory.congr_hom (CC := fun T : Type w => T)
      (congrArg (fun m => m.app (op Z)) (eqP.counitIso.inv_hom_id_app F.obj)) (F.obj.map g.op x₁)
    have h2 := ConcreteCategory.congr_hom (CC := fun T : Type w => T)
      (congrArg (fun m => m.app (op Z)) (eqP.counitIso.inv_hom_id_app F.obj)) (F.obj.map g.op x₂)
    exact h1.symm.trans (hbij.trans h2)
  have hsurj : ∀ (W : (Over U)ᵒᵖ), Function.Surjective (u.hom.app W) := by
    intro W y
    have hηP_surj : Presheaf.IsLocallySurjective J ηP := (J.W_toSheafify pF.left).isLocallySurjective
    have hηU_inj : Presheaf.IsLocallyInjective J ηU := (J.W_toSheafify (yoneda.obj U)).isLocallyInjective
    have hcov1 : Presheaf.imageSieve ηP y.1 ∈ J W.unop.left := hηP_surj.imageSieve_mem y.1
    have hcov_img : Presheaf.imageSieve u.hom y ∈ (J.over U) W.unop := by
      change (Sieve.overEquiv W.unop) (Presheaf.imageSieve u.hom y) ∈ J W.unop.left
      refine J.transitive hcov1 _ ?_
      intro Z g hg
      obtain ⟨x_g, hx_g⟩ := hg
      have hηU_eq : ηU.app (op Z) (pF.hom.app (op Z) x_g) = ηU.app (op Z) (g ≫ W.unop.hom) := by
        have h1 : ηU.app (op Z) (pF.hom.app (op Z) x_g) =
            ((presheafToSheaf J (Type w)).map pF.hom).hom.app (op Z) (ηP.app (op Z) x_g) :=
          ConcreteCategory.congr_hom (CC := fun T : Type w => T)
            (congrArg (fun m => m.app (op Z)) ((sheafificationAdjunction J (Type w)).unit.naturality pF.hom)) x_g
        rw [h1, hx_g]
        change ((presheafToSheaf J (Type w)).map pF.hom).hom.app (op Z)
            (((presheafToSheaf J (Type w)).obj pF.left).obj.map g.op y.1) =
          ηU.app (op Z) (g ≫ W.unop.hom)
        have hy2 : ((presheafToSheaf J (Type w)).map pF.hom).hom.app (op W.unop.left) y.1 =
            ηU.app (op W.unop.left) W.unop.hom := y.2
        let ηU' : yoneda.obj U ⟶ ((presheafToSheaf J (Type w)).obj (yoneda.obj U)).obj := ηU
        rw [natTrans_app_map ((presheafToSheaf J (Type w)).map pF.hom).hom g.op y.1, hy2]
        change ((presheafToSheaf J (Type w)).obj (yoneda.obj U)).obj.map g.op (ηU'.app (op W.unop.left) W.unop.hom) =
          ηU'.app (op Z) (g ≫ W.unop.hom)
        rw [← natTrans_app_map ηU' g.op W.unop.hom]
        rfl
      have hcov2 := hηU_inj.equalizerSieve_mem _ _ hηU_eq
      refine J.superset_covering ?_ hcov2
      intro Z' k hk
      change (Sieve.overEquiv W.unop (Presheaf.imageSieve u.hom y)).arrows (k ≫ g)
      rw [Sieve.overEquiv_iff]
      have hpf : pF.hom.app (op Z') (pF.left.map k.op x_g) = (k ≫ g) ≫ W.unop.hom := by
        rw [natTrans_app_map pF.hom k.op x_g]
        exact hk.trans (Category.assoc k g W.unop.hom).symm
      have hpf' : pF.hom.app (op Z') (pF.left.map k.op x_g) =
          yonedaEquiv (unop ((Yoneda.fullyFaithful.overEquivCostructuredArrow U).op.symm.inverse.obj
            (op (Over.mk ((k ≫ g) ≫ W.unop.hom))))).hom := by
        change pF.hom.app (op Z') (pF.left.map k.op x_g) = yonedaEquiv (yoneda.map ((k ≫ g) ≫ W.unop.hom))
        rw [yonedaEquiv_yoneda_map]
        exact hpf
      let x' : F.obj.obj (op (Over.mk ((k ≫ g) ≫ W.unop.hom))) :=
        (eqP.counitIso.hom.app F.obj).app (op (Over.mk ((k ≫ g) ≫ W.unop.hom)))
          ⟨pF.left.map k.op x_g, ⟨hpf'⟩⟩
      refine ⟨x', ?_⟩
      apply Subtype.ext
      rw [hu_app]
      have hcancel := ConcreteCategory.congr_hom (CC := fun T : Type w => T)
        (congrArg (fun m => m.app (op (Over.mk ((k ≫ g) ≫ W.unop.hom))))
          (eqP.counitIso.hom_inv_id_app F.obj))
        ⟨pF.left.map k.op x_g, ⟨hpf'⟩⟩
      have hcancel' : ((eqP.counitIso.inv.app F.obj).app (op (Over.mk ((k ≫ g) ≫ W.unop.hom))) x').1 =
          pF.left.map k.op x_g :=
        congrArg Subtype.val hcancel
      let ηP' : pF.left ⟶ ((presheafToSheaf J (Type w)).obj pF.left).obj := ηP
      rw [hcancel']
      change ηP'.app (op Z') (pF.left.map k.op x_g) =
        ((presheafToSheaf J (Type w)).obj pF.left).obj.map (k ≫ g).op y.1
      rw [natTrans_app_map ηP' k.op x_g, hx_g]
      change ((presheafToSheaf J (Type w)).obj pF.left).obj.map k.op
          (((presheafToSheaf J (Type w)).obj pF.left).obj.map g.op y.1) =
        ((presheafToSheaf J (Type w)).obj pF.left).obj.map (k ≫ g).op y.1
      rw [← map_comp_apply ((presheafToSheaf J (Type w)).obj pF.left).obj g.op k.op y.1]
      rfl
    let tF : Presieve.FamilyOfElements F.obj (Presheaf.imageSieve u.hom y).arrows :=
      fun _ _ hf => hf.choose
    have hu_nat : ∀ {A B : (Over U)ᵒᵖ} (h : A ⟶ B) (a : F.obj.obj A),
        u.hom.app B (F.obj.map h a) =
          ((toSliceFunctor (J := J) U).obj ((fromSliceFunctor (J := J) U).obj F)).obj.map h (u.hom.app A a) :=
      fun h a => natTrans_app_map u.hom h a
    have htF : tF.Compatible := by
      intro Z₁ Z₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
      apply hinj (op Z)
      rw [hu_nat g₁.op, hu_nat g₂.op, hf₁.choose_spec, hf₂.choose_spec]
      let G₀ : (Over U)ᵒᵖ ⥤ Type w := ((toSliceFunctor (J := J) U).obj ((fromSliceFunctor (J := J) U).obj F)).obj
      change G₀.map g₁.op (G₀.map f₁.op y) = G₀.map g₂.op (G₀.map f₂.op y)
      rw [← map_comp_apply G₀ f₁.op g₁.op y, ← map_comp_apply G₀ f₂.op g₂.op y]
      change G₀.map (g₁ ≫ f₁).op y = G₀.map (g₂ ≫ f₂).op y
      rw [hcomm]
    obtain ⟨x, hx_amalg, _⟩ :=
      ((isSheaf_iff_isSheaf_of_type (J.over U) F.obj).mp F.property _ hcov_img) tF htF
    refine ⟨x, ?_⟩
    have hGsep := ((isSheaf_iff_isSheaf_of_type (J.over U) _).mp
      ((toSliceFunctor (J := J) U).obj ((fromSliceFunctor (J := J) U).obj F)).property _ hcov_img).isSeparatedFor
    apply hGsep.ext
    intro Z f hf
    rw [← hu_nat f.op x, hx_amalg f hf]
    exact hf.choose_spec
  have hApp : ∀ W, IsIso (u.hom.app W) := fun W =>
    (isIso_iff_bijective (u.hom.app W)).mpr ⟨hinj W, hsurj W⟩
  have : IsIso ((sheafToPresheaf (J.over U) (Type w)).map u) :=
    (NatTrans.isIso_iff_isIso_app u.hom).mpr hApp
  exact isIso_of_reflects_iso u (sheafToPresheaf (J.over U) (Type w))

private def sliceEquiv (U : C) :
    Sheaf (J.over U) (Type w) ≌ Over ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) :=
  haveI : IsIso (fromToSliceAdj (J := J) U).unit := fromToSliceAdj_isIso_unit U
  haveI : IsIso (fromToSliceAdj (J := J) U).counit := fromToSliceAdj_isIso_counit U
  (fromToSliceAdj (J := J) U).toEquivalence

private def prodOverCompToSliceIso (U : C) :
    prodOverFunctor (J := J) U ⋙ (sliceEquiv (J := J) U).inverse ≅
      J.overPullback (Type w) U :=
  NatIso.ofComponents (fun E => ObjectProperty.isoMk _ (NatIso.ofComponents (fun W => by
    let Uhat := (presheafToSheaf J (Type w)).obj (yoneda.obj U)
    let ηU := (sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)
    let F : Sheaf J (Type w) ⥤ Type w := sheafToPresheaf J (Type w) ⋙ (evaluation _ _).obj (op W.unop.left)
    let eProd : (Limits.prod E Uhat).obj.obj (op W.unop.left) ≃
        E.obj.obj (op W.unop.left) × Uhat.obj.obj (op W.unop.left) :=
      typeProdEquiv F (isLimitOfPreserves F (prodIsProd E Uhat))
    exact Equiv.toIso
      { toFun := fun g => (eProd g.1).1
        invFun := fun e =>
          ⟨eProd.symm (e, ηU.app (op W.unop.left) W.unop.hom), by
            change (eProd (eProd.symm (e, ηU.app (op W.unop.left) W.unop.hom))).2 = _
            rw [Equiv.apply_symm_apply]⟩
        left_inv := fun g => by
          apply Subtype.ext; apply eProd.injective; rw [Equiv.apply_symm_apply]
          exact Prod.ext rfl g.2.symm
        right_inv := fun e =>
          congrArg Prod.fst (Equiv.apply_symm_apply eProd (e, ηU.app (op W.unop.left) W.unop.hom)) })
    (fun {W₁ W₂} h => ConcreteCategory.hom_ext _ _ fun g =>
      natTrans_app_map (Limits.prod.fst (X := E) (Y := (presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom
        h.unop.left.op g.1)))
    (fun {E₁ E₂} f => by
      ext W g
      have h1 : Limits.prod.map f (𝟙 ((presheafToSheaf J (Type w)).obj (yoneda.obj U))) ≫
          Limits.prod.fst = Limits.prod.fst ≫ f := by simp
      exact ConcreteCategory.congr_hom (CC := fun T : Type w => T)
        (congrArg (fun m => m.hom.app (op W.unop.left)) h1) g.1)

private def overPullbackCompFromSliceIso (U : C) :
    J.overPullback (Type w) U ⋙ (sliceEquiv (J := J) U).functor ≅
      prodOverFunctor (J := J) U :=
  Functor.isoWhiskerRight (prodOverCompToSliceIso (J := J) U).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (prodOverFunctor (J := J) U) (sliceEquiv (J := J) U).counitIso ≪≫
    Functor.rightUnitor _

end SliceEquiv

private lemma adj_map_homEquiv_comp_counit {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {X : C} {Y : D} (h : L.obj X ⟶ Y) :
    L.map (adj.homEquiv X Y h) ≫ adj.counit.app Y = h :=
  ((adj.homEquiv_counit (g := adj.homEquiv X Y h)).symm).trans (Equiv.symm_apply_apply _ h)

private def geometricIsoOfLeftIso {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {f g : GeometricMorphism J K} (alpha : f.L ≅ g.L) :
    GeometricMorphism.Iso f g := by
  let beta : f.R ≅ g.R :=
    NatIso.ofComponents (fun Y =>
      { hom := g.adj.homEquiv (f.R.obj Y) Y (alpha.inv.app (f.R.obj Y) ≫ f.adj.counit.app Y)
        inv := f.adj.homEquiv (g.R.obj Y) Y (alpha.hom.app (g.R.obj Y) ≫ g.adj.counit.app Y)
        hom_inv_id := by
          apply (f.adj.homEquiv (f.R.obj Y) Y).symm.injective
          rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
            f.L.map_comp, Category.assoc, adj_map_homEquiv_comp_counit f.adj,
            alpha.hom.naturality_assoc, adj_map_homEquiv_comp_counit g.adj,
            Iso.hom_inv_id_app_assoc, f.L.map_id, Category.id_comp]
        inv_hom_id := by
          apply (g.adj.homEquiv (g.R.obj Y) Y).symm.injective
          rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
            g.L.map_comp, Category.assoc, adj_map_homEquiv_comp_counit g.adj,
            alpha.inv.naturality_assoc, adj_map_homEquiv_comp_counit f.adj,
            Iso.inv_hom_id_app_assoc, g.L.map_id, Category.id_comp] })
      (fun {Y₁ Y₂} k => by
        dsimp only
        apply (g.adj.homEquiv (f.R.obj Y₁) Y₂).symm.injective
        have hcG := g.adj.counit.naturality k
        have hcF := f.adj.counit.naturality k
        dsimp only [Functor.comp_map, Functor.id_map] at hcG hcF
        rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
          g.L.map_comp, g.L.map_comp, Category.assoc, Category.assoc,
          adj_map_homEquiv_comp_counit g.adj, hcG,
          ← Category.assoc (g.L.map ((g.adj.homEquiv _ _) _)),
          adj_map_homEquiv_comp_counit g.adj,
          Category.assoc, alpha.inv.naturality_assoc, hcF])
  refine { alpha := alpha, beta := beta, unit_compat := ?_, counit_compat := ?_ }
  · refine NatTrans.ext (funext fun X => ?_)
    apply (g.adj.homEquiv X (g.L.obj X)).symm.injective
    dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, beta,
      NatIso.ofComponents_hom_app, Functor.comp_obj, Functor.id_obj]
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
      g.L.map_comp, g.L.map_comp, Category.assoc, Category.assoc]
    have hbeta : g.L.map ((g.adj.homEquiv (f.R.obj (g.L.obj X)) (g.L.obj X))
        (alpha.inv.app (f.R.obj (g.L.obj X)) ≫ f.adj.counit.app (g.L.obj X))) ≫
        g.adj.counit.app (g.L.obj X) =
        alpha.inv.app (f.R.obj (g.L.obj X)) ≫ f.adj.counit.app (g.L.obj X) :=
      adj_map_homEquiv_comp_counit g.adj _
    have hcF := f.adj.counit.naturality (alpha.hom.app X)
    dsimp only [Functor.comp_map, Functor.id_map] at hcF
    rw [hbeta, g.adj.left_triangle_components,
      alpha.inv.naturality_assoc, alpha.inv.naturality_assoc,
      hcF, f.adj.left_triangle_components_assoc, Iso.inv_hom_id_app]
  · refine NatTrans.ext (funext fun Y => ?_)
    dsimp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, beta,
      NatIso.ofComponents_hom_app, Functor.comp_obj, Functor.id_obj]
    rw [alpha.hom.naturality_assoc, adj_map_homEquiv_comp_counit g.adj,
      Iso.hom_inv_id_app_assoc]

/-- A section, over V, of the inverse image of the sheafified representable of U induces a
ringed-topos morphism from the slice at V to the slice at U lying over φ; module pullback along
it carries the restriction of an R-module M to the slice at U to the restriction at V of the
module pullback of M along φ. -/
@[blueprint "ringed_topos_chart_slice_factorization_section"]
theorem ringedToposChartSliceFactorizationFromSection
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasSheafify J (Type w)] [HasSheafify K (Type w)]
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : Sheaf.RingedToposMorphism R S) (U : C) (V : D)
    (p : (φ.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).obj.obj (op V))
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasSheafify (J.over U) AddCommGrpCat.{w}]
    [HasSheafify (K.over V) AddCommGrpCat.{w}] :
    ∃ ψ : Sheaf.RingedToposMorphism (R.over U) (S.over V),
      ∀ M : SheafOfModules.{w} (ringCatSheaf R),
        Nonempty (((CategoryTheory.Sheaf.modulePullback.{w} (R.over U) (S.over V) ψ).obj
            (M.over U)) ≅ (((CategoryTheory.Sheaf.modulePullback.{w} R S φ).obj M).over V)) := by
  let Uhat : Sheaf J (Type w) := (presheafToSheaf J (Type w)).obj (yoneda.obj U)
  let Vhat : Sheaf K (Type w) := (presheafToSheaf K (Type w)).obj (yoneda.obj V)
  let pHat : Vhat ⟶ φ.geometric.L.obj Uhat :=
    ((sheafificationAdjunction K (Type w)).homEquiv (yoneda.obj V) (φ.geometric.L.obj Uhat)).symm
      (yonedaEquiv.symm p)
  obtain ⟨rEt, eEt, _, hRingEt, _, ⟨hModEt⟩⟩ := sliceProjectionRingedMorphism R U
  obtain ⟨rFl, eFl, _, hRingFl, _, ⟨hModFl⟩⟩ := sliceProjectionRingedMorphism S V
  let eA := sliceEquiv (J := J) U
  let eB := sliceEquiv (J := K) V
  let κA := overPullbackCompFromSliceIso (J := J) U
  let κB := prodOverCompToSliceIso (J := K) V
  let Ls : Over Uhat ⥤ Over Vhat := Over.post φ.geometric.L ⋙ Over.pullback pHat
  let Rs : Over Vhat ⥤ Over Uhat :=
    piFunctor pHat ⋙ Over.post φ.geometric.R ⋙ Over.pullback (φ.geometric.adj.unit.app Uhat)
  have hAdjOver : Ls ⊣ Rs :=
    (Over.postAdjunctionLeft φ.geometric.adj).comp (pullbackPiAdj pHat)
  let : PreservesFiniteLimits φ.geometric.L := φ.geometric.preservesFiniteLimits
  have : PreservesFiniteLimits Ls := inferInstance
  let sqOver : prodOverFunctor (J := J) U ⋙ Ls ≅ φ.geometric.L ⋙ prodOverFunctor (J := K) V :=
    NatIso.ofComponents (fun E => by
      let pE : Limits.prod (φ.geometric.L.obj E) (φ.geometric.L.obj Uhat) ≅
          ((Over.post φ.geometric.L).obj ((prodOverFunctor (J := J) U).obj E)).left :=
        (PreservesLimitPair.iso φ.geometric.L E Uhat).symm
      let fE : ((Over.post φ.geometric.L).obj ((prodOverFunctor (J := J) U).obj E)).left ⟶
          φ.geometric.L.obj Uhat :=
        ((Over.post φ.geometric.L).obj ((prodOverFunctor (J := J) U).obj E)).hom
      have hsnd : pE.hom ≫ fE = Limits.prod.snd :=
        PreservesLimitPair.iso_inv_snd φ.geometric.L E Uhat
      let toHom : pullback fE pHat ⟶ Limits.prod (φ.geometric.L.obj E) Vhat :=
        Limits.prod.lift
          (pullback.fst (f := fE) (g := pHat) ≫ pE.inv ≫ Limits.prod.fst)
          (pullback.snd (f := fE) (g := pHat))
      have hinv : (Limits.prod.map (𝟙 _) pHat ≫ pE.hom) ≫ fE = Limits.prod.snd ≫ pHat := by
        rw [Category.assoc, hsnd, Limits.prod.map_snd]
      let invHom : Limits.prod (φ.geometric.L.obj E) Vhat ⟶ pullback fE pHat :=
        pullback.lift
          (Limits.prod.map (𝟙 _) pHat ≫ pE.hom)
          Limits.prod.snd
          hinv
      have hhom_inv : toHom ≫ invHom = 𝟙 (pullback fE pHat) := by
        apply pullback.hom_ext
        · have hcond : pullback.fst (f := fE) (g := pHat) ≫ pE.inv ≫ Limits.prod.snd =
              pullback.snd (f := fE) (g := pHat) ≫ pHat := by
            have h1 : pE.inv ≫ Limits.prod.snd = fE := by
              rw [← hsnd, Iso.inv_hom_id_assoc]
            rw [h1, pullback.condition]
          dsimp only [toHom, invHom]
          rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← Category.assoc, ← Iso.eq_comp_inv]
          apply Limits.prod.hom_ext
          · simp only [Category.assoc, Limits.prod.map_fst, Category.comp_id, Limits.prod.lift_fst]
          · simp only [Category.assoc, Limits.prod.map_snd, Limits.prod.lift_snd_assoc]
            exact hcond.symm
        · dsimp only [toHom, invHom]
          rw [Category.assoc, pullback.lift_snd, Limits.prod.lift_snd, Category.id_comp]
      have hinv_hom : invHom ≫ toHom = 𝟙 (Limits.prod (φ.geometric.L.obj E) Vhat) := by
        apply Limits.prod.hom_ext
        · dsimp only [toHom, invHom]
          rw [Category.assoc, Limits.prod.lift_fst, pullback.lift_fst_assoc, Category.assoc,
            Iso.hom_inv_id_assoc, Limits.prod.map_fst, Category.comp_id, Category.id_comp]
        · dsimp only [toHom, invHom]
          rw [Category.assoc, Limits.prod.lift_snd, pullback.lift_snd, Category.id_comp]
      exact Over.isoMk { hom := toHom, inv := invHom, hom_inv_id := hhom_inv, inv_hom_id := hinv_hom }
        (Limits.prod.lift_snd _ _)) (fun {E₁ E₂} f => by
      ext1
      let fE₁ := ((Over.post φ.geometric.L).obj ((prodOverFunctor (J := J) U).obj E₁)).hom
      let fE₂ := ((Over.post φ.geometric.L).obj ((prodOverFunctor (J := J) U).obj E₂)).hom
      let mf := ((Over.post φ.geometric.L).map ((prodOverFunctor (J := J) U).map f)).left
      have hcommP : (pullback.fst (f := fE₁) (g := pHat) ≫ mf) ≫ fE₂ =
          pullback.snd (f := fE₁) (g := pHat) ≫ pHat := by
        rw [Category.assoc, Over.w ((Over.post φ.geometric.L).map ((prodOverFunctor (J := J) U).map f)),
          pullback.condition]
      let iso₁ : Limits.prod (φ.geometric.L.obj E₁) (φ.geometric.L.obj Uhat) ≅
          ((Over.post φ.geometric.L).obj ((prodOverFunctor (J := J) U).obj E₁)).left :=
        (PreservesLimitPair.iso φ.geometric.L E₁ Uhat).symm
      let iso₂ : Limits.prod (φ.geometric.L.obj E₂) (φ.geometric.L.obj Uhat) ≅
          ((Over.post φ.geometric.L).obj ((prodOverFunctor (J := J) U).obj E₂)).left :=
        (PreservesLimitPair.iso φ.geometric.L E₂ Uhat).symm
      change pullback.lift (pullback.fst (f := fE₁) (g := pHat) ≫ mf)
          (pullback.snd (f := fE₁) (g := pHat)) hcommP ≫
          Limits.prod.lift (pullback.fst (f := fE₂) (g := pHat) ≫ iso₂.inv ≫ Limits.prod.fst)
          (pullback.snd (f := fE₂) (g := pHat)) =
        Limits.prod.lift (pullback.fst (f := fE₁) (g := pHat) ≫ iso₁.inv ≫ Limits.prod.fst)
          (pullback.snd (f := fE₁) (g := pHat)) ≫
          Limits.prod.map (φ.geometric.L.map f) (𝟙 Vhat)
      apply Limits.prod.hom_ext
      · rw [Category.assoc, Limits.prod.lift_fst, pullback.lift_fst_assoc,
          Category.assoc (Limits.prod.lift _ _), Limits.prod.map_fst, Limits.prod.lift_fst_assoc]
        have hcomp : mf ≫ iso₂.inv ≫ Limits.prod.fst =
            iso₁.inv ≫ Limits.prod.fst ≫ φ.geometric.L.map f := by
          change φ.geometric.L.map (Limits.prod.map f (𝟙 Uhat)) ≫
              (PreservesLimitPair.iso φ.geometric.L E₂ Uhat).hom ≫ Limits.prod.fst =
            (PreservesLimitPair.iso φ.geometric.L E₁ Uhat).hom ≫
              Limits.prod.fst ≫ φ.geometric.L.map f
          rw [PreservesLimitPair.iso_hom, PreservesLimitPair.iso_hom,
            prodComparison_fst, ← Category.assoc (prodComparison _ _ _),
            prodComparison_fst, ← φ.geometric.L.map_comp,
            ← φ.geometric.L.map_comp, Limits.prod.map_fst]
        simp only [Category.assoc, hcomp]
      · rw [Category.assoc, Limits.prod.lift_snd, pullback.lift_snd,
          Category.assoc, Limits.prod.map_snd, Limits.prod.lift_snd_assoc, Category.comp_id])
  let Lψ : Sheaf (J.over U) (Type w) ⥤ Sheaf (K.over V) (Type w) :=
    eA.functor ⋙ Ls ⋙ eB.inverse
  let Rψ : Sheaf (K.over V) (Type w) ⥤ Sheaf (J.over U) (Type w) :=
    eB.functor ⋙ Rs ⋙ eA.inverse
  have hAdjψ : Lψ ⊣ Rψ :=
    (eA.toAdjunction.comp hAdjOver).comp eB.symm.toAdjunction
  have : PreservesFiniteLimits Lψ := inferInstance
  let ψGeom : GeometricMorphism (J.over U) (K.over V) :=
    { L := Lψ
      R := Rψ
      adj := hAdjψ }
  let alphaIso : rEt.geometric.L ⋙ ψGeom.L ≅ φ.geometric.L ⋙ rFl.geometric.L :=
    Functor.isoWhiskerRight eEt (eA.functor ⋙ Ls ⋙ eB.inverse) ≪≫
    (Functor.associator (J.overPullback (Type w) U) eA.functor (Ls ⋙ eB.inverse)).symm ≪≫
    Functor.isoWhiskerRight κA (Ls ⋙ eB.inverse) ≪≫
    (Functor.associator (prodOverFunctor (J := J) U) Ls eB.inverse).symm ≪≫
    Functor.isoWhiskerRight sqOver eB.inverse ≪≫
    Functor.associator φ.geometric.L (prodOverFunctor (J := K) V) eB.inverse ≪≫
    Functor.isoWhiskerLeft φ.geometric.L κB ≪≫
    Functor.isoWhiskerLeft φ.geometric.L eFl.symm
  let alpha : GeometricMorphism.Iso
      (GeometricMorphism.comp rEt.geometric ψGeom)
      (GeometricMorphism.comp φ.geometric rFl.geometric) :=
    geometricIsoOfLeftIso alphaIso
  obtain ⟨sliceStructureMap, hStruct⟩ :=
    chartSliceRingedUpgrade R S φ U V rEt rFl eEt eFl hRingEt hRingFl ψGeom alpha
  let ψ : Sheaf.RingedToposMorphism (R.over U) (S.over V) :=
    ⟨ψGeom, sliceStructureMap⟩
  let square : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rEt ψ)
      (Sheaf.RingedToposMorphism.comp φ rFl) :=
    ⟨alpha, by simpa [ψ, Sheaf.RingedToposMorphism.comp] using hStruct⟩
  refine ⟨ψ, fun M => ?_⟩
  have hMod : SheafOfModules.overFunctor (ringCatSheaf R) U ⋙
        Sheaf.modulePullback (R.over U) (S.over V) ψ ≅
      Sheaf.modulePullback R S φ ⋙
        SheafOfModules.overFunctor (ringCatSheaf S) V :=
    Functor.isoWhiskerRight hModEt.symm (Sheaf.modulePullback (R.over U) (S.over V) ψ) ≪≫
    (Sheaf.modulePullbackCompIso rEt ψ).symm ≪≫
    Sheaf.modulePullbackTwoIso square ≪≫
    Sheaf.modulePullbackCompIso φ rFl ≪≫
    Functor.isoWhiskerLeft (Sheaf.modulePullback R S φ) hModFl
  exact ⟨hMod.app M⟩

end HodgeAtoms.Stack
