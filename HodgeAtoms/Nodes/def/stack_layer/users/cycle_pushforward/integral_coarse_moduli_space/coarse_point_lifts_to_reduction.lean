module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt

/-!
# Points of a stack with a reduced étale atlas lift along a reduction monomorphism

Given a stack in groupoids `W` with a reduced étale surjective atlas `p : h_U ⟶ W`,
an algebraic space `M` with a morphism `π_W : W ⟶ M`, and a monomorphism `ι : M_red ⟶ M`
through which every map from a reduced scheme factors, every `W`-point over a scheme `T`
lifts to `M_red` by fppf descent.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open Opposite

namespace HodgeAtoms.Stack

universe u

/-- Every `W`-point lifts along a monomorphism `ι : M_red ⟶ M` through which all morphisms from
reduced schemes factor, provided `W` has a reduced étale surjective atlas `p : h_U ⟶ W`. -/
@[blueprint "coarse_point_lifts_to_reduction"]
theorem coarse_point_lifts_to_reduction
    (W : StackInGroupoids.{u})
    (M : AlgSpace.{u})
    (π_W : StackInGroupoids.Hom W (ofAlgSpace M))
    (M_red : AlgSpace.{u}) (ι : M_red ⟶ M)
    (hι_mono : Mono ι.hom)
    (hMred_fac : ∀ (V : Scheme.{u}) [IsReduced V] (v : yoneda.obj V ⟶ M.obj),
      ∃ v' : yoneda.obj V ⟶ M_red.obj, v' ≫ ι.hom = v)
    (U : Scheme.{u}) [IsReduced U]
    (p : StackInGroupoids.Hom (schemeStack U) W)
    (hp_et : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hp_surj : IsRepresentableWith (HoldsViaSome @Surjective) p) :
    ∀ (T : Scheme.{u}) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ m' : M_red.obj.obj (op T),
        ι.hom.app (op T) m' = pt M.obj ((π_W.app ⟨op T⟩).toFunctor.obj w) := by
  intro T w
  have hι_inj : ∀ S : Scheme.{u}, Function.Injective (ι.hom.app (op S)) := fun S => by
    have : Mono (ι.hom.app (op S)) := inferInstance
    exact (CategoryTheory.mono_iff_injective _).mp inferInstance
  -- Step 1: Factor `p ≫ π_W : h_U ⟶ M` through `ι : M_red ⟶ M` since `U` is reduced.
  let u : yoneda.obj U ⟶ M.obj := homOfStrongTrans (p.vcomp π_W)
  obtain ⟨u', hu'⟩ := hMred_fac U u
  -- Step 2: Represent `w` by a strong transformation `t : schemeStack T ⟶ W`.
  let F := W.toSchPseudofunctor
  let discEq : ∀ {S : Scheme.{u}} {x y : (schemeStack T).toSchPseudofunctor.obj ⟨op S⟩}
      (_k : x ⟶ y), x = y := by
    intro S x y k
    have h := hom_eq (yoneda.obj T) k
    cases x with
    | up x =>
      cases y with
      | up y =>
        cases x; cases y
        exact congrArg (fun z => ULift.up (Discrete.mk z)) h
  have hmap2_eq : ∀ {d : LocallyDiscrete Scheme.{u}ᵒᵖ} {f₁ f₂ : ⟨op T⟩ ⟶ d}
      (α : f₁ ⟶ f₂),
      (F.map₂ α).toNatTrans.app w = eqToHom (congrArg (fun k => (F.map k).toFunctor.obj w)
        (by cases f₁; cases f₂; exact congrArg _ (Discrete.eq_of_hom α))) := by
    intro d f₁ f₂ α
    have heq : f₁ = f₂ := by cases f₁; cases f₂; exact congrArg _ (Discrete.eq_of_hom α)
    subst heq
    have hα : α = 𝟙 f₁ := Subsingleton.elim _ _
    rw [hα, F.map₂_id]
    rfl
  let t : (schemeStack T).toSchPseudofunctor.StrongTrans F :=
    { app := fun b =>
        Cat.Hom.ofFunctor
          { obj := fun x => (F.map (pt (yoneda.obj T) x).op.toLoc).toFunctor.obj w
            map := fun {x y} k => eqToHom (by
              have hxy : x = y := discEq k
              subst hxy; rfl)
            map_id := fun _ => by simp
            map_comp := fun {x y z} f g => by simp }
      naturality := fun {a b} v =>
        Cat.Hom.isoMk
          (NatIso.ofComponents
            (fun x =>
              (Cat.Hom.toNatIso (F.mapComp (pt (yoneda.obj T) x).op.toLoc v)).app w)
            (fun {x y} k => by
              have hxy : x = y := discEq k
              subst hxy
              have hk : k = 𝟙 x := by cases k; rfl
              subst hk
              simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]))
      naturality_naturality := fun {a b} {v₁ v₂} η => by
        have hv : v₁ = v₂ := by
          cases v₁; cases v₂; exact congrArg _ (Discrete.eq_of_hom η)
        subst hv
        have hη : η = 𝟙 v₁ := Subsingleton.elim _ _
        rw [hη]
        simp
      naturality_id := fun a => by
        ext x
        change (F.mapComp (pt (yoneda.obj T) x).op.toLoc (𝟙 a)).hom.toNatTrans.app w ≫
            (F.mapId a).hom.toNatTrans.app ((F.map (pt (yoneda.obj T) x).op.toLoc).toFunctor.obj w) = _
        have h := F.mapComp_id_right_hom_app (pt (yoneda.obj T) x).op.toLoc w
        rw [h, Category.assoc]
        have hcancel : (F.mapId a).inv.toNatTrans.app
              ((F.map (pt (yoneda.obj T) x).op.toLoc).toFunctor.obj w) ≫
            (F.mapId a).hom.toNatTrans.app
              ((F.map (pt (yoneda.obj T) x).op.toLoc).toFunctor.obj w) = 𝟙 _ := by
          simp
        rw [hcancel]
        trans (F.map₂ (Bicategory.rightUnitor (pt (yoneda.obj T) x).op.toLoc).hom).toNatTrans.app w
        · exact Category.comp_id _
        · rw [hmap2_eq]
          simp
          rfl
      naturality_comp := fun {a b c} v₁ v₂ => by
        ext x
        have h := F.mapComp_assoc_right_hom_app (pt (yoneda.obj T) x).op.toLoc v₁ v₂ w
        rw [hmap2_eq] at h
        simp
        exact h }
  -- Step 3: Get an étale surjective scheme cover `f : V ⟶ T` factoring through `p` and `t`.
  obtain ⟨R₁, ⟨π₁, hπ₁_et⟩⟩ := hp_et.2.2 T t
  obtain ⟨R₂, ⟨π₂, hπ₂_surj⟩⟩ := hp_surj.2.2 T t
  obtain ⟨e, he⟩ := space_representation_iso_over_base R₁ R₂
  let V : Scheme.{u} := π₁.U
  let f : V ⟶ T := yoneda.preimage (π₁.a ≫ R₁.toBase)
  have hf_et : Etale f := hπ₁_et
  have hf_surj : Surjective f := by
    let f₂ : π₂.U ⟶ T := yoneda.preimage (π₂.a ≫ R₂.toBase)
    have hf₂_surj : Surjective f₂ := hπ₂_surj
    let q₂ : yoneda.obj π₂.U ⟶ R₁.space := π₂.a ≫ e.inv
    let hr := π₁.isEtaleAtlas.relativelyRepresentable
    let Z : Scheme.{u} := hr.pullback q₂
    let fst : Z ⟶ V := yoneda.preimage (hr.fst q₂)
    let snd : Z ⟶ π₂.U := hr.snd q₂
    have hsnd_surj : Surjective snd := π₁.isEtaleAtlas.surjective_snd q₂
    have hsq_yoneda : yoneda.map (fst ≫ f) = yoneda.map (snd ≫ f₂) := by
      rw [yoneda.map_comp, yoneda.map_comp]
      change yoneda.map (yoneda.preimage (hr.fst q₂)) ≫ yoneda.map (yoneda.preimage (π₁.a ≫ R₁.toBase)) =
        yoneda.map snd ≫ yoneda.map (yoneda.preimage (π₂.a ≫ R₂.toBase))
      rw [yoneda.map_preimage, yoneda.map_preimage, yoneda.map_preimage, ← Category.assoc, hr.w q₂]
      simp [q₂, snd, ← he, Category.assoc]
    have hsq : fst ≫ f = snd ≫ f₂ := yoneda.map_injective hsq_yoneda
    have hcomp_surj : Surjective (fst ≫ f) := by
      rw [hsq]
      infer_instance
    rcases hcomp_surj with ⟨hsurj⟩
    refine ⟨fun y => ?_⟩
    obtain ⟨z, hz⟩ := hsurj y
    exact ⟨fst z, by simpa using hz⟩
  let xV : R₁.space.obj (op V) := yonedaEquiv π₁.a
  let objV := (R₁.equiv (op V)).obj (show ULift.{u + 1} (Discrete (R₁.space.obj (op V))) from ⟨⟨xV⟩⟩)
  let g : V ⟶ U := pt (yoneda.obj U) objV.fst
  have hobjV_snd : pt (yoneda.obj T) objV.snd = f := by
    have h1 : f = yonedaEquiv (π₁.a ≫ R₁.toBase) := by
      have hmp : yoneda.map f = π₁.a ≫ R₁.toBase := yoneda.map_preimage (π₁.a ≫ R₁.toBase)
      rw [← hmp]
      exact (Category.id_comp f).symm
    rw [h1, yonedaEquiv_comp]
    rfl
  have hfg : ι.hom.app (op V) (u'.app (op V) g) =
      M.obj.map f.op (pt M.obj ((π_W.app ⟨op T⟩).toFunctor.obj w)) := by
    have hu'_app : ι.hom.app (op V) (u'.app (op V) g) = u.app (op V) g :=
      congrFun (congrArg (fun φ => φ.app (op V)) hu') g
    rw [hu'_app]
    have hu_val : u.app (op V) g =
        pt M.obj ((π_W.app ⟨op V⟩).toFunctor.obj ((p.app ⟨op V⟩).toFunctor.obj objV.fst)) := by
      change pt M.obj ((π_W.app ⟨op V⟩).toFunctor.obj
        ((p.app ⟨op V⟩).toFunctor.obj ⟨⟨pt (yoneda.obj U) objV.fst⟩⟩)) = _
      cases hfst : objV.fst with
      | up d => cases d; rfl
    rw [hu_val]
    have hiso : pt M.obj ((π_W.app ⟨op V⟩).toFunctor.obj ((p.app ⟨op V⟩).toFunctor.obj objV.fst)) =
        pt M.obj ((π_W.app ⟨op V⟩).toFunctor.obj ((t.app ⟨op V⟩).toFunctor.obj objV.snd)) :=
      hom_eq M.obj ((π_W.app ⟨op V⟩).toFunctor.map objV.iso.hom)
    rw [hiso]
    have ht_val : (t.app ⟨op V⟩).toFunctor.obj objV.snd =
        (F.map f.op.toLoc).toFunctor.obj w := by
      change (F.map (pt (yoneda.obj T) objV.snd).op.toLoc).toFunctor.obj w = _
      rw [hobjV_snd]
    rw [ht_val]
    have hnat : pt M.obj ((π_W.app ⟨op V⟩).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj w)) =
        pt M.obj (((ofAlgSpace M).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          ((π_W.app ⟨op T⟩).toFunctor.obj w)) :=
      hom_eq M.obj ((Cat.Hom.toNatIso (π_W.naturality f.op.toLoc)).hom.app w)
    exact hnat.trans (pt_map M.obj f ((π_W.app ⟨op T⟩).toFunctor.obj w))
  -- Step 4: Descend `s := u'.app (op V) g` along the fppf cover `f : V ⟶ T`.
  have hS : Sieve.generate (Presieve.singleton f) ∈ Scheme.fppfTopology T :=
    Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage f)
  let s : M_red.obj.obj (op V) := u'.app (op V) g
  have hMred_sheaf : Presieve.IsSheaf Scheme.fppfTopology M_red.obj :=
    (isSheaf_iff_isSheaf_of_type _ _).1 M_red.property.isSheaf
  have hM_sheaf : Presieve.IsSheaf Scheme.fppfTopology M.obj :=
    (isSheaf_iff_isSheaf_of_type _ _).1 M.property.isSheaf
  have hs_eq : ∀ {Z : Scheme.{u}} (l₁ l₂ : Z ⟶ V), l₁ ≫ f = l₂ ≫ f →
      M_red.obj.map l₁.op s = M_red.obj.map l₂.op s := by
    intro Z l₁ l₂ hl
    apply hι_inj Z
    rw [NatTrans.naturality_apply ι.hom, NatTrans.naturality_apply ι.hom]
    change M.obj.map l₁.op (ι.hom.app (op V) (u'.app (op V) g)) =
      M.obj.map l₂.op (ι.hom.app (op V) (u'.app (op V) g))
    rw [hfg, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hl]
  let fam : Presieve.FamilyOfElements M_red.obj (Sieve.generate (Presieve.singleton f)).arrows :=
    fun Z k hk =>
      let h : ∃ l : Z ⟶ V, l ≫ f = k := by
        rcases hk with ⟨W', l, g', hg', rfl⟩
        cases hg'
        exact ⟨l, rfl⟩
      M_red.obj.map h.choose.op s
  have hfam_eq : ∀ {Z : Scheme.{u}} (k : Z ⟶ T) (l : Z ⟶ V) (_hl : l ≫ f = k)
      (hk : (Sieve.generate (Presieve.singleton f)).arrows k),
      fam k hk = M_red.obj.map l.op s := by
    intro Z k l hl hk
    dsimp only [fam]
    exact hs_eq _ l ((Exists.choose_spec (p := fun l' : Z ⟶ V => l' ≫ f = k) _).trans hl.symm)
  have hfam_compat : fam.Compatible := by
    intro Z₁ Z₂ Y g₁ g₂ k₁ k₂ hk₁ hk₂ hcomm
    rcases hk₁ with ⟨W₁, l₁, g₁', hg₁', rfl⟩
    cases hg₁'
    rcases hk₂ with ⟨W₂, l₂, g₂', hg₂', rfl⟩
    cases hg₂'
    have hmem₁ : (Sieve.generate (Presieve.singleton f)).arrows (l₁ ≫ f) :=
      ⟨V, l₁, f, Presieve.singleton.mk, rfl⟩
    have hmem₂ : (Sieve.generate (Presieve.singleton f)).arrows (l₂ ≫ f) :=
      ⟨V, l₂, f, Presieve.singleton.mk, rfl⟩
    rw [hfam_eq (l₁ ≫ f) l₁ rfl hmem₁, hfam_eq (l₂ ≫ f) l₂ rfl hmem₂,
      ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
    exact hs_eq (g₁ ≫ l₁) (g₂ ≫ l₂) (by simpa [Category.assoc] using hcomm)
  obtain ⟨m', hm'_amalg, _⟩ := hMred_sheaf _ hS fam hfam_compat
  have hm'_eq : M_red.obj.map f.op m' = s := by
    have hmem : (Sieve.generate (Presieve.singleton f)).arrows f :=
      Sieve.le_generate (Presieve.singleton f) V f (Presieve.singleton.mk)
    rw [hm'_amalg f hmem, hfam_eq f (𝟙 V) (Category.id_comp f) hmem]
    simp
  refine ⟨m', ?_⟩
  apply (hM_sheaf _ hS).isSeparatedFor.ext
  rintro Z k ⟨W', l, _, ⟨⟩, rfl⟩
  rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
  congr 1
  rw [← NatTrans.naturality_apply ι.hom, hm'_eq]
  exact hfg

end HodgeAtoms.Stack
