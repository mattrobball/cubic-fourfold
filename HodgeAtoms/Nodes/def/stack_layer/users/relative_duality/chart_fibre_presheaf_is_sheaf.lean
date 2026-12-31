module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_presheaf_public.chartFibrePresheaf

/-! # The fibre product of two charts is an fppf sheaf -/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For charts `(V₁, v₁)`, `(V₂, v₂)` of a Deligne--Mumford stack `X`, the fibre product
presheaf `T ↦ {(x₁, x₂, e : v₁(x₁) ≅ v₂(x₂))}` is an fppf sheaf. -/
@[blueprint "def.stack_layer.users.relative_duality.chart_fibre_presheaf_is_sheaf"]
theorem chartFibrePresheaf_isSheaf (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    (U₁ U₂ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    Presheaf.IsSheaf Scheme.fppfTopology (chartFibrePresheaf U₁ U₂) := by
  have _ := hX
  have : X.toSchPseudofunctor.IsStack Scheme.fppfTopology := X.isStack
  have : X.toSchPseudofunctor.IsPrestack Scheme.fppfTopology := inferInstance
  have hU₁ : Presieve.IsSheaf Scheme.fppfTopology U₁.V.obj :=
    (isSheaf_iff_isSheaf_of_type _ _).1 U₁.V.property.isSheaf
  have hU₂ : Presieve.IsSheaf Scheme.fppfTopology U₂.V.obj :=
    (isSheaf_iff_isSheaf_of_type _ _).1 U₂.V.property.isSheaf
  have hdisc_eq {A : Type u} {a b : ULift.{u + 1} (Discrete A)} (f g : a ⟶ b) : f = g := by
    cases f; cases g; congr 1
  have hmap_fst {T W : Scheme.{u}} (f : W ⟶ T) (p : (chartFibrePresheaf U₁ U₂).obj (op T)) :
      ((chartFibrePresheaf U₁ U₂).map f.op p).fst.as = U₁.V.obj.map f.op p.fst.as := rfl
  have hmap_snd {T W : Scheme.{u}} (f : W ⟶ T) (p : (chartFibrePresheaf U₁ U₂).obj (op T)) :
      ((chartFibrePresheaf U₁ U₂).map f.op p).snd.as = U₂.V.obj.map f.op p.snd.as := rfl
  have hmap_iso {T W : Scheme.{u}} (f : W ⟶ T) (p : (chartFibrePresheaf U₁ U₂).obj (op T)) :
      ((chartFibrePresheaf U₁ U₂).map f.op p).iso.hom =
        (U₁.v.naturality f.op.toLoc).hom.toNatTrans.app (ULift.up p.fst) ≫
          (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map p.iso.hom ≫
          (U₂.v.naturality f.op.toLoc).inv.toNatTrans.app (ULift.up p.snd) := by
    change ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} U₁.v U₂.v f.op).obj
      ⟨ULift.up p.fst, ULift.up p.snd, p.iso⟩).iso.hom = _
    rfl
  have heq_iso {W : Scheme.{u}} {a b : (chartFibrePresheaf U₁ U₂).obj (op W)} (h : a = b) :
      a.iso.hom =
        (U₁.v.app ⟨op W⟩).toFunctor.map
            (eqToHom (show (ULift.up a.fst : (ofAlgSpace U₁.V).toSchPseudofunctor.obj ⟨op W⟩) =
              ULift.up b.fst from congrArg (fun z => ULift.up z.fst) h)) ≫
          b.iso.hom ≫
          (U₂.v.app ⟨op W⟩).toFunctor.map
            (eqToHom (show (ULift.up b.snd : (ofAlgSpace U₂.V).toSchPseudofunctor.obj ⟨op W⟩) =
              ULift.up a.snd from congrArg (fun z => ULift.up z.snd) h.symm)) := by
    subst h
    erw [eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
  rw [isSheaf_iff_isSheaf_of_type]
  intro T S hS
  rw [← Presieve.isSeparatedFor_and_exists_isAmalgamation_iff_isSheafFor]
  have hU₁S : Presieve.IsSheafFor U₁.V.obj S.arrows := hU₁ S hS
  have hU₂S : Presieve.IsSheafFor U₂.V.obj S.arrows := hU₂ S hS
  let S_over : Sieve (Over.mk (𝟙 T)) := (Sieve.overEquiv (Over.mk (𝟙 T))).symm S
  have hS_over : S_over ∈ (Scheme.fppfTopology.over T) (Over.mk (𝟙 T)) := by
    rw [GrothendieckTopology.mem_over_iff, OrderIso.apply_symm_apply]
    exact hS
  have hS_of {Z : Over T} {f : Z ⟶ Over.mk (𝟙 T)} (hf : S_over.arrows f) : S.arrows Z.hom := by
    have h1 : f.left = Z.hom := by simpa using Over.w f
    rw [← h1]
    exact hf
  have hpresheaf_eval {M N : X.toSchPseudofunctor.obj (.mk (op T))} (φ : M ⟶ N)
      {Z : Over T} (f : Z ⟶ Over.mk (𝟙 T)) :
      (X.toSchPseudofunctor.presheafHom M N).map f.op
          (X.toSchPseudofunctor.presheafHomObjHomEquiv φ) =
        (X.toSchPseudofunctor.map Z.hom.op.toLoc).toFunctor.map φ := by
    obtain ⟨Z, g, rfl⟩ := Z.mk_surjective
    obtain rfl : f = Over.homMk g (by simp) := by ext; simpa using Over.w f
    change Pseudofunctor.LocallyDiscreteOpToCat.pullHom
      (X.toSchPseudofunctor.presheafHomObjHomEquiv φ) g g g
      (Category.comp_id g) (Category.comp_id g) = _
    simp [Pseudofunctor.presheafHomObjHomEquiv, Pseudofunctor.LocallyDiscreteOpToCat.pullHom,
      Pseudofunctor.mapComp'_id_comp_hom_app, Pseudofunctor.mapComp'_id_comp_inv_app,
      ← Functor.map_comp]
    congr 1
    change (X.toSchPseudofunctor.mapId (.mk (op T))).inv.toNatTrans.app M ≫
        ((X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app M ≫ φ ≫
          (X.toSchPseudofunctor.mapId (.mk (op T))).inv.toNatTrans.app N) ≫
        (X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app N = φ
    have hM :
        (X.toSchPseudofunctor.mapId (.mk (op T))).inv.toNatTrans.app M ≫
          (X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app M = 𝟙 _ :=
      ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId (.mk (op T)))).app M).inv_hom_id
    have hN :
        (X.toSchPseudofunctor.mapId (.mk (op T))).inv.toNatTrans.app N ≫
          (X.toSchPseudofunctor.mapId (.mk (op T))).hom.toNatTrans.app N = 𝟙 _ :=
      ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId (.mk (op T)))).app N).inv_hom_id
    simp only [Category.assoc, hN]
    rw [← Category.assoc, hM, Category.id_comp]
    exact Category.comp_id φ
  constructor
  · -- Separation
    intro family t₁ t₂ ht₁ ht₂
    have hfst_as : t₁.fst.as = t₂.fst.as := by
      refine hU₁S.isSeparatedFor.ext fun W f hf => ?_
      have h1 := congrArg (fun p => p.fst.as) (ht₁ f hf)
      have h2 := congrArg (fun p => p.fst.as) (ht₂ f hf)
      exact h1.trans h2.symm
    have hsnd_as : t₁.snd.as = t₂.snd.as := by
      refine hU₂S.isSeparatedFor.ext fun W f hf => ?_
      have h1 := congrArg (fun p => p.snd.as) (ht₁ f hf)
      have h2 := congrArg (fun p => p.snd.as) (ht₂ f hf)
      exact h1.trans h2.symm
    obtain ⟨⟨x₁⟩, ⟨x₂⟩, e₁⟩ := t₁
    obtain ⟨⟨y₁⟩, ⟨y₂⟩, e₂⟩ := t₂
    dsimp at hfst_as hsnd_as
    subst hfst_as
    subst hsnd_as
    congr 1
    apply Iso.ext
    refine X.toSchPseudofunctor.presheafHomObjHomEquiv.injective ?_
    refine (((isSheaf_iff_isSheaf_of_type _ _).1
      (Pseudofunctor.IsPrestack.isSheaf Scheme.fppfTopology
        ((U₁.v.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk x₁)))
        ((U₂.v.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk x₂))))).isSeparated _
      hS_over).ext fun Z f hf => ?_
    refine (hpresheaf_eval e₁.hom f).trans (Eq.trans ?_ (hpresheaf_eval e₂.hom f).symm)
    have hZ := (ht₁ Z.hom (hS_of hf)).trans (ht₂ Z.hom (hS_of hf)).symm
    have hiso_eq :
        ((chartFibrePresheaf U₁ U₂).map Z.hom.op ⟨⟨x₁⟩, ⟨x₂⟩, e₁⟩).iso.hom =
          ((chartFibrePresheaf U₁ U₂).map Z.hom.op ⟨⟨x₁⟩, ⟨x₂⟩, e₂⟩).iso.hom := by
      have h' := heq_iso hZ
      erw [eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id] at h'
      exact h'
    have hiso_eq' :
        (U₁.v.naturality Z.hom.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x₁)) ≫
            (X.toSchPseudofunctor.map Z.hom.op.toLoc).toFunctor.map e₁.hom ≫
            (U₂.v.naturality Z.hom.op.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk x₂)) =
          (U₁.v.naturality Z.hom.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x₁)) ≫
            (X.toSchPseudofunctor.map Z.hom.op.toLoc).toFunctor.map e₂.hom ≫
            (U₂.v.naturality Z.hom.op.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk x₂)) :=
      (hmap_iso Z.hom ⟨⟨x₁⟩, ⟨x₂⟩, e₁⟩).symm.trans
        (hiso_eq.trans (hmap_iso Z.hom ⟨⟨x₁⟩, ⟨x₂⟩, e₂⟩))
    have : IsIso ((U₁.v.naturality Z.hom.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x₁))) :=
      ⟨(U₁.v.naturality Z.hom.op.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk x₁)),
        ((Cat.Hom.toNatIso (U₁.v.naturality Z.hom.op.toLoc)).app _).hom_inv_id,
        ((Cat.Hom.toNatIso (U₁.v.naturality Z.hom.op.toLoc)).app _).inv_hom_id⟩
    have : IsIso ((U₂.v.naturality Z.hom.op.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk x₂))) :=
      ⟨(U₂.v.naturality Z.hom.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x₂)),
        ((Cat.Hom.toNatIso (U₂.v.naturality Z.hom.op.toLoc)).app _).inv_hom_id,
        ((Cat.Hom.toNatIso (U₂.v.naturality Z.hom.op.toLoc)).app _).hom_inv_id⟩
    exact (cancel_mono ((U₂.v.naturality Z.hom.op.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk x₂)))).1
      ((cancel_epi ((U₁.v.naturality Z.hom.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x₁)))).1
        hiso_eq')
  · -- Amalgamation
    intro family hcompat
    let fam₁ : Presieve.FamilyOfElements U₁.V.obj S.arrows := fun _ f hf => (family f hf).fst.as
    have hcompat₁ : fam₁.Compatible := fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ fac => by
      have h := congrArg (fun p => p.fst.as) (hcompat g₁ g₂ h₁ h₂ fac)
      simpa only [fam₁, hmap_fst] using h
    let x₁ : U₁.V.obj.obj (op T) := hU₁S.amalgamate fam₁ hcompat₁
    have hx₁ : ∀ ⦃W : Scheme.{u}⦄ (f : W ⟶ T) (hf : S.arrows f),
        U₁.V.obj.map f.op x₁ = (family f hf).fst.as :=
      hU₁S.isAmalgamation hcompat₁
    let fam₂ : Presieve.FamilyOfElements U₂.V.obj S.arrows := fun _ f hf => (family f hf).snd.as
    have hcompat₂ : fam₂.Compatible := fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ fac => by
      have h := congrArg (fun p => p.snd.as) (hcompat g₁ g₂ h₁ h₂ fac)
      simpa only [fam₂, hmap_snd] using h
    let x₂ : U₂.V.obj.obj (op T) := hU₂S.amalgamate fam₂ hcompat₂
    have hx₂ : ∀ ⦃W : Scheme.{u}⦄ (f : W ⟶ T) (hf : S.arrows f),
        U₂.V.obj.map f.op x₂ = (family f hf).snd.as :=
      hU₂S.isAmalgamation hcompat₂
    let M : X.toSchPseudofunctor.obj (.mk (op T)) :=
      (U₁.v.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk x₁))
    let N : X.toSchPseudofunctor.obj (.mk (op T)) :=
      (U₂.v.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk x₂))
    let α₁ : ∀ ⦃W : Scheme.{u}⦄ (f : W ⟶ T) (hf : S.arrows f),
        ((ofAlgSpace U₁.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            (ULift.up (Discrete.mk x₁)) ⟶ ULift.up (family f hf).fst :=
      fun _ f hf => eqToHom (ULift.ext (Discrete.ext (hx₁ f hf)))
    let α₂ : ∀ ⦃W : Scheme.{u}⦄ (f : W ⟶ T) (hf : S.arrows f),
        ULift.up (family f hf).snd ⟶
          ((ofAlgSpace U₂.V).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            (ULift.up (Discrete.mk x₂)) :=
      fun _ f hf => eqToHom (ULift.ext (Discrete.ext (hx₂ f hf).symm))
    let famHom : Presieve.FamilyOfElements (X.toSchPseudofunctor.presheafHom M N) S_over.arrows :=
      fun Z f hf =>
        (U₁.v.naturality Z.hom.op.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk x₁)) ≫
          (U₁.v.app ⟨op Z.left⟩).toFunctor.map (α₁ Z.hom (hS_of hf)) ≫
          (family Z.hom (hS_of hf)).iso.hom ≫
          (U₂.v.app ⟨op Z.left⟩).toFunctor.map (α₂ Z.hom (hS_of hf)) ≫
          (U₂.v.naturality Z.hom.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x₂))
    have hcompatHom : famHom.Compatible := by
      rw [Presieve.compatible_iff_sieveCompatible]
      intro Z Z' f g hf
      obtain ⟨Z', h', rfl⟩ := Z'.mk_surjective
      have hg_eq : g = Over.homMk g.left (Over.w g) := by ext; rfl
      rw [hg_eq]
      suffices hstep : ∀ (gL : Z' ⟶ Z.left) (h'' : Z' ⟶ T) (hg : gL ≫ Z.hom = h''),
          let g' : Over.mk h'' ⟶ Z := Over.homMk gL hg
          famHom (g' ≫ f) (S_over.downward_closed hf g') =
            (X.toSchPseudofunctor.presheafHom M N).map g'.op (famHom f hf) by
        exact hstep g.left h' (Over.w g)
      rintro gL _ rfl
      dsimp only
      let g' : Over.mk (gL ≫ Z.hom) ⟶ Z := Over.homMk gL rfl
      change famHom (g' ≫ f) (S_over.downward_closed hf g') =
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom (famHom f hf) gL
          (gL ≫ Z.hom) (gL ≫ Z.hom) rfl rfl
      dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom, famHom, g',
        Over.mk_left, Over.mk_hom]
      set u : LocallyDiscrete.mk (op T) ⟶ LocallyDiscrete.mk (op Z.left) := Z.hom.op.toLoc
      set v : LocallyDiscrete.mk (op Z.left) ⟶ LocallyDiscrete.mk (op Z') := gL.op.toLoc
      have hmapComp'_hom :
          (X.toSchPseudofunctor.mapComp' u v (gL ≫ Z.hom).op.toLoc rfl).hom.toNatTrans.app M =
            (X.toSchPseudofunctor.mapComp u v).hom.toNatTrans.app M := by
        simp [Pseudofunctor.mapComp']
        erw [Category.id_comp]
      have hmapComp'_inv :
          (X.toSchPseudofunctor.mapComp' u v (gL ≫ Z.hom).op.toLoc rfl).inv.toNatTrans.app N =
            (X.toSchPseudofunctor.mapComp u v).inv.toNatTrans.app N := by
        simp [Pseudofunctor.mapComp']
        erw [Category.comp_id]
      rw [hmapComp'_hom, hmapComp'_inv]
      erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
        CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
      -- Rewrite `(X.map v).map (family Z.hom _).iso.hom` via `hmap_iso` and compatibility of `family`.
      have hfam_compat :
          (chartFibrePresheaf U₁ U₂).map gL.op (family Z.hom (hS_of hf)) =
            family (gL ≫ Z.hom) (hS_of (S_over.downward_closed hf g')) :=
        (hcompat.to_sieveCompatible Z.hom gL (hS_of hf)).symm
      have hp_iso :
          (X.toSchPseudofunctor.map v).toFunctor.map (family Z.hom (hS_of hf)).iso.hom =
            (U₁.v.naturality v).inv.toNatTrans.app (ULift.up (family Z.hom (hS_of hf)).fst) ≫
              (U₁.v.app ⟨op Z'⟩).toFunctor.map
                (eqToHom (show (ULift.up ((chartFibrePresheaf U₁ U₂).map gL.op
                    (family Z.hom (hS_of hf))).fst :
                    (ofAlgSpace U₁.V).toSchPseudofunctor.obj ⟨op Z'⟩) =
                  ULift.up (family (gL ≫ Z.hom) (hS_of (S_over.downward_closed hf g'))).fst from
                  congrArg (fun z => ULift.up z.fst) hfam_compat)) ≫
              (family (gL ≫ Z.hom) (hS_of (S_over.downward_closed hf g'))).iso.hom ≫
              (U₂.v.app ⟨op Z'⟩).toFunctor.map
                (eqToHom (show (ULift.up (family (gL ≫ Z.hom)
                    (hS_of (S_over.downward_closed hf g'))).snd :
                    (ofAlgSpace U₂.V).toSchPseudofunctor.obj ⟨op Z'⟩) =
                  ULift.up ((chartFibrePresheaf U₁ U₂).map gL.op
                    (family Z.hom (hS_of hf))).snd from
                  congrArg (fun z => ULift.up z.snd) hfam_compat.symm)) ≫
              (U₂.v.naturality v).hom.toNatTrans.app (ULift.up (family Z.hom (hS_of hf)).snd) := by
        have hp₀ :
            (X.toSchPseudofunctor.map v).toFunctor.map (family Z.hom (hS_of hf)).iso.hom =
              (U₁.v.naturality v).inv.toNatTrans.app (ULift.up (family Z.hom (hS_of hf)).fst) ≫
                ((chartFibrePresheaf U₁ U₂).map gL.op (family Z.hom (hS_of hf))).iso.hom ≫
                (U₂.v.naturality v).hom.toNatTrans.app (ULift.up (family Z.hom (hS_of hf)).snd) := by
          erw [hmap_iso gL (family Z.hom (hS_of hf))]
          have h1 :
              (U₁.v.naturality v).inv.toNatTrans.app (ULift.up (family Z.hom (hS_of hf)).fst) ≫
                (U₁.v.naturality v).hom.toNatTrans.app (ULift.up (family Z.hom (hS_of hf)).fst) = 𝟙 _ :=
            ((Cat.Hom.toNatIso (U₁.v.naturality v)).app _).inv_hom_id
          have h2 :
              (U₂.v.naturality v).inv.toNatTrans.app (ULift.up (family Z.hom (hS_of hf)).snd) ≫
                (U₂.v.naturality v).hom.toNatTrans.app (ULift.up (family Z.hom (hS_of hf)).snd) = 𝟙 _ :=
            ((Cat.Hom.toNatIso (U₂.v.naturality v)).app _).inv_hom_id
          erw [Category.assoc, Category.assoc, h2, Category.comp_id, ← Category.assoc, h1,
            Category.id_comp]
        rw [hp₀, heq_iso hfam_compat]
        erw [Category.assoc, Category.assoc]
        rfl
      erw [hp_iso]
      repeat erw [Category.assoc]
      -- Naturality of `(U₁.v.naturality v).inv` and `(U₂.v.naturality v).hom`.
      have hnat₁ := (U₁.v.naturality v).inv.toNatTrans.naturality (α₁ Z.hom (hS_of hf))
      have hnat₂ := (U₂.v.naturality v).hom.toNatTrans.naturality (α₂ Z.hom (hS_of hf))
      dsimp only [Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_map] at hnat₁ hnat₂
      erw [reassoc_of% hnat₁]
      -- Naturality of `U₁.v` on composition `u ≫ v`.
      have hcomp₁ := Pseudofunctor.StrongTrans.naturality_comp_inv_app U₁.v u v
        (ULift.up (Discrete.mk x₁))
      have hcomp₁' :
          (X.toSchPseudofunctor.mapComp u v).hom.toNatTrans.app M ≫
            (X.toSchPseudofunctor.map v).toFunctor.map
              ((U₁.v.naturality u).inv.toNatTrans.app (ULift.up (Discrete.mk x₁))) ≫
            (U₁.v.naturality v).inv.toNatTrans.app
              (((ofAlgSpace U₁.V).toSchPseudofunctor.map u).toFunctor.obj
                (ULift.up (Discrete.mk x₁))) =
          (U₁.v.naturality (gL ≫ Z.hom).op.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk x₁)) ≫
            (U₁.v.app ⟨op Z'⟩).toFunctor.map
              (((ofAlgSpace U₁.V).toSchPseudofunctor.mapComp u v).hom.toNatTrans.app
                (ULift.up (Discrete.mk x₁))) := by
        erw [hcomp₁, Category.assoc, Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp]
        have hid :
            ((ofAlgSpace U₁.V).toSchPseudofunctor.mapComp u v).inv.toNatTrans.app
                (ULift.up (Discrete.mk x₁)) ≫
              ((ofAlgSpace U₁.V).toSchPseudofunctor.mapComp u v).hom.toNatTrans.app
                (ULift.up (Discrete.mk x₁)) = 𝟙 _ :=
          ((Cat.Hom.toNatIso ((ofAlgSpace U₁.V).toSchPseudofunctor.mapComp u v)).app _).inv_hom_id
        erw [hid, CategoryTheory.Functor.map_id, Category.comp_id]
        rfl
      erw [reassoc_of% hcomp₁']
      -- Naturality of `U₂.v` on composition `u ≫ v`.
      have hcomp₂ := Pseudofunctor.StrongTrans.naturality_comp_hom_app U₂.v u v
        (ULift.up (Discrete.mk x₂))
      have hcomp₂' :
          (U₂.v.naturality v).hom.toNatTrans.app
              (((ofAlgSpace U₂.V).toSchPseudofunctor.map u).toFunctor.obj
                (ULift.up (Discrete.mk x₂))) ≫
            (X.toSchPseudofunctor.map v).toFunctor.map
              ((U₂.v.naturality u).hom.toNatTrans.app (ULift.up (Discrete.mk x₂))) ≫
            (X.toSchPseudofunctor.mapComp u v).inv.toNatTrans.app N =
          (U₂.v.app ⟨op Z'⟩).toFunctor.map
              (((ofAlgSpace U₂.V).toSchPseudofunctor.mapComp u v).inv.toNatTrans.app
                (ULift.up (Discrete.mk x₂))) ≫
            (U₂.v.naturality (gL ≫ Z.hom).op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x₂)) := by
        erw [hcomp₂, ← Category.assoc, ← Category.assoc, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
        have hid :
            ((ofAlgSpace U₂.V).toSchPseudofunctor.mapComp u v).inv.toNatTrans.app
                (ULift.up (Discrete.mk x₂)) ≫
              ((ofAlgSpace U₂.V).toSchPseudofunctor.mapComp u v).hom.toNatTrans.app
                (ULift.up (Discrete.mk x₂)) = 𝟙 _ :=
          ((Cat.Hom.toNatIso ((ofAlgSpace U₂.V).toSchPseudofunctor.mapComp u v)).app _).inv_hom_id
        rw [hid, CategoryTheory.Functor.map_id, Category.id_comp]
        rfl
      erw [← reassoc_of% hnat₂, hcomp₂']
      repeat erw [Category.assoc]
      congr 1
      erw [← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp_assoc]
      congr 1
      · congr 1
        exact hdisc_eq _ _
      · congr 1
        erw [← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp_assoc]
        congr 1
        congr 1
        exact hdisc_eq _ _
    have hHomS : Presieve.IsSheafFor (X.toSchPseudofunctor.presheafHom M N) S_over.arrows :=
      ((isSheaf_iff_isSheaf_of_type _ _).1
        (Pseudofunctor.IsPrestack.isSheaf Scheme.fppfTopology M N)).isSheafFor _
        (by simpa using hS_over)
    let e_hom : M ⟶ N :=
      X.toSchPseudofunctor.presheafHomObjHomEquiv.symm (hHomS.amalgamate famHom hcompatHom)
    let e : M ≅ N := @asIso _ _ _ _ e_hom ((X.isGroupoid T).all_isIso e_hom)
    refine ⟨⟨Discrete.mk x₁, Discrete.mk x₂, e⟩, fun W f hf => ?_⟩
    let f_over : Over.mk f ⟶ Over.mk (𝟙 T) := Over.homMk f (Category.comp_id f)
    have hf_over : S_over.arrows f_over := hf
    have he_spec :
        (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map e_hom =
          famHom f_over hf_over := by
      have h1 := hHomS.isAmalgamation hcompatHom f_over hf_over
      rw [← Equiv.apply_symm_apply X.toSchPseudofunctor.presheafHomObjHomEquiv
        (hHomS.amalgamate famHom hcompatHom)] at h1
      exact (hpresheaf_eval e_hom f_over).symm.trans h1
    have hiso_spec :
        ((chartFibrePresheaf U₁ U₂).map f.op ⟨Discrete.mk x₁, Discrete.mk x₂, e⟩).iso.hom =
          (U₁.v.app ⟨op W⟩).toFunctor.map (α₁ f hf) ≫
            (family f hf).iso.hom ≫
            (U₂.v.app ⟨op W⟩).toFunctor.map (α₂ f hf) := by
      refine (hmap_iso f ⟨Discrete.mk x₁, Discrete.mk x₂, e⟩).trans ?_
      change (U₁.v.naturality f.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x₁)) ≫
          (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map e_hom ≫
          (U₂.v.naturality f.op.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk x₂)) = _
      rw [he_spec]
      dsimp only [famHom, f_over, Over.mk_left, Over.mk_hom]
      have h1 :
          (U₁.v.naturality f.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x₁)) ≫
            (U₁.v.naturality f.op.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk x₁)) = 𝟙 _ :=
        ((Cat.Hom.toNatIso (U₁.v.naturality f.op.toLoc)).app _).hom_inv_id
      have h2 :
          (U₂.v.naturality f.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x₂)) ≫
            (U₂.v.naturality f.op.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk x₂)) = 𝟙 _ :=
        ((Cat.Hom.toNatIso (U₂.v.naturality f.op.toLoc)).app _).hom_inv_id
      rw [← Category.assoc]
      erw [← Category.assoc, h1, Category.id_comp, Category.assoc, Category.assoc,
        Category.assoc, h2, Category.comp_id]
    have hcp_ext {a b : (chartFibrePresheaf U₁ U₂).obj (op W)}
        (h₁ : a.fst.as = b.fst.as) (h₂ : a.snd.as = b.snd.as)
        (hiso : a.iso.hom =
          (U₁.v.app ⟨op W⟩).toFunctor.map
              (eqToHom (show (ULift.up a.fst : (ofAlgSpace U₁.V).toSchPseudofunctor.obj ⟨op W⟩) =
                ULift.up b.fst from ULift.ext (Discrete.ext h₁))) ≫
            b.iso.hom ≫
            (U₂.v.app ⟨op W⟩).toFunctor.map
              (eqToHom (show (ULift.up b.snd : (ofAlgSpace U₂.V).toSchPseudofunctor.obj ⟨op W⟩) =
                ULift.up a.snd from ULift.ext (Discrete.ext h₂.symm)))) :
        a = b := by
      obtain ⟨⟨a₁⟩, ⟨a₂⟩, ea⟩ := a
      obtain ⟨⟨b₁⟩, ⟨b₂⟩, eb⟩ := b
      dsimp only at h₁ h₂ hiso
      subst h₁
      subst h₂
      congr 1
      apply Iso.ext
      erw [eqToHom_refl, eqToHom_refl, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
        Category.id_comp, Category.comp_id] at hiso
      exact hiso
    exact hcp_ext (hx₁ f hf) (hx₂ f hf) hiso_spec

end HodgeAtoms.Stack
