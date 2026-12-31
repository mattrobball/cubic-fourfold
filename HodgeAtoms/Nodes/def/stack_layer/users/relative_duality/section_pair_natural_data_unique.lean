module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Natural pointwise data `(q, α)` satisfying the two pointwise equations,
unique among such pairs, assembles to the unique morphism of charts whose
restriction of `s` is `τ`. -/
@[blueprint "section_pair_natural_data_unique"]
theorem sectionPair_natural_data_unique {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hX hY).obj (op U))
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (τ : (sectionPairPresheaf f V hX hY).obj (op W))
    (qpt : ∀ B : AlgebraicGeometry.Scheme.{u}ᵒᵖ, W.V.obj.obj B → U.V.obj.obj B)
    (αpt : ∀ (B : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : W.V.obj.obj B),
      (W.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
        (U.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk (qpt B x))))
    (hptq : ∀ (B : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : W.V.obj.obj B),
      ∃ h1 : s.1.hom.app B (qpt B x) = τ.1.hom.app B x,
        (V.v.app ⟨B⟩).toFunctor.map
            (eqToHom (congrArg
              (fun t : V.V.obj.obj B =>
                (ULift.up (Discrete.mk t) :
                  (ofAlgSpace V.V).toSchPseudofunctor.obj ⟨B⟩)) h1)) ≫
          (τ.2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk x)) =
        (s.2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk (qpt B x))) ≫
          (f.app ⟨B⟩).toFunctor.map (αpt B x).inv)
    (huniq : ∀ (B : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : W.V.obj.obj B)
        (p : Σ q : U.V.obj.obj B,
          (W.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
            (U.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk q))),
      (∃ h1 : s.1.hom.app B p.1 = τ.1.hom.app B x,
        (V.v.app ⟨B⟩).toFunctor.map
            (eqToHom (congrArg
              (fun t : V.V.obj.obj B =>
                (ULift.up (Discrete.mk t) :
                  (ofAlgSpace V.V).toSchPseudofunctor.obj ⟨B⟩)) h1)) ≫
          (τ.2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk x)) =
        (s.2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk p.1)) ≫
          (f.app ⟨B⟩).toFunctor.map p.2.inv) → p = ⟨qpt B x, αpt B x⟩)
    (hqnat : ∀ {B B' : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (u : B ⟶ B')
        (x : W.V.obj.obj B), U.V.obj.map u (qpt B x) = qpt B' (W.V.obj.map u x))
    (hαnat : ∀ {B B' : AlgebraicGeometry.Scheme.{u}ᵒᵖ} (u : B ⟶ B')
        (x : W.V.obj.obj B),
        (W.v.naturality u.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk x)) ≫
            (Y.toSchPseudofunctor.map u.toLoc).toFunctor.map (αpt B x).hom =
          (αpt B' (W.V.obj.map u x)).hom ≫
            (U.v.app ⟨B'⟩).toFunctor.map
              (⟨(hqnat u x).symm⟩ :
                (ULift.up (Discrete.mk (qpt B' (W.V.obj.map u x))) :
                  ULift.{u + 1} (Discrete (U.V.obj.obj B'))) ⟶
                (ULift.up (Discrete.mk (U.V.obj.map u (qpt B x))) :
                  ULift.{u + 1} (Discrete (U.V.obj.obj B')))) ≫
            (U.v.naturality u.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk (qpt B x)))) :
    ∃ a : W ⟶ U, (sectionPairPresheaf f V hX hY).map a.op s = τ ∧
      ∀ a' : W ⟶ U, (sectionPairPresheaf f V hX hY).map a'.op s = τ → a' = a := by
  classical
  let qNat : W.V.obj ⟶ U.V.obj :=
    { app := fun B => TypeCat.ofHom (qpt B)
      naturality := by
        intro B B' u
        ext x
        exact (hqnat u x).symm }
  let q : W.V ⟶ U.V := ObjectProperty.homMk qNat
  have hqapp : ∀ (B : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : W.V.obj.obj B),
      q.hom.app B x = qpt B x := fun B x => rfl
  let a : W ⟶ U := EtaleSiteHom.ofComponents q (fun B x => αpt B x)
    (fun {B B'} u x => hαnat u x)
  have hφa : a.φ = q := rfl
  have hαa : ∀ (B : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : W.V.obj.obj B),
      a.α B x = αpt B x := fun B x => etaleSiteHom_α_ofComponents q _ _ B x
  refine ⟨a, ?_, ?_⟩
  · rcases s with ⟨φs, ηs⟩
    rcases τ with ⟨φτ, ητ⟩
    have hφ : a.φ ≫ φs = φτ := by
      ext B x
      obtain ⟨h1, -⟩ := hptq B x
      exact h1
    subst hφ
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply Iso.ext
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro Tloc
    apply Cat.Hom₂.ext
    ext y
    rcases y with ⟨⟨x⟩⟩
    obtain ⟨h1, h2⟩ := hptq Tloc.as x
    have hfactor : (V.v.app ⟨Tloc.as⟩).toFunctor.map
        (eqToHom (congrArg
          (fun t : V.V.obj.obj Tloc.as =>
            (ULift.up (Discrete.mk t) :
              (ofAlgSpace V.V).toSchPseudofunctor.obj ⟨Tloc.as⟩)) h1)) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    rw [hfactor] at h2
    have h2' : (ηs.hom.as.app ⟨Tloc.as⟩).toNatTrans.app
        (ULift.up (Discrete.mk (qpt Tloc.as x))) ≫
        (f.app ⟨Tloc.as⟩).toFunctor.map (αpt Tloc.as x).inv =
      (ητ.hom.as.app ⟨Tloc.as⟩).toNatTrans.app (ULift.up (Discrete.mk x)) :=
      h2.symm.trans (Category.id_comp _)
    change (ηs.hom.as.app Tloc).toNatTrans.app
        (ULift.up (Discrete.mk (a.φ.hom.app Tloc.as x))) ≫
        ((f.app ⟨Tloc.as⟩).toFunctor.mapIso (a.α Tloc.as x).symm).hom =
      (ητ.hom.as.app Tloc).toNatTrans.app (ULift.up (Discrete.mk x))
    simp only [hαa]
    exact h2'
  · intro a' ha'
    rcases s with ⟨φs, ηs⟩
    rcases τ with ⟨φτ, ητ⟩
    have hφcomp : a'.φ ≫ φs = φτ := congrArg Sigma.fst ha'
    subst hφcomp
    have hpair : ∀ (B : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : W.V.obj.obj B),
        (⟨a'.φ.hom.app B x, a'.α B x⟩ :
          Σ q : U.V.obj.obj B,
            (W.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk x)) ≅
              (U.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk q))) =
          ⟨qpt B x, αpt B x⟩ := by
      intro B x
      apply huniq B x
      have hη : ((sectionPairPresheaf f V hX hY).map a'.op ⟨φs, ηs⟩).2 = ητ :=
        eq_of_heq (Sigma.ext_iff.1 ha').2
      have happ := congrArg
        (fun e => (e.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk x))) hη
      change (ηs.hom.as.app ⟨B⟩).toNatTrans.app
          (ULift.up (Discrete.mk (a'.φ.hom.app B x))) ≫
          ((f.app ⟨B⟩).toFunctor.mapIso (a'.α B x).symm).hom =
        (ητ.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk x)) at happ
      have h1' : φs.hom.app B (a'.φ.hom.app B x) = (a'.φ ≫ φs).hom.app B x := rfl
      refine ⟨h1', ?_⟩
      have hfactor : (V.v.app ⟨B⟩).toFunctor.map
          (eqToHom (congrArg
            (fun t : V.V.obj.obj B =>
              (ULift.up (Discrete.mk t) :
                (ofAlgSpace V.V).toSchPseudofunctor.obj ⟨B⟩)) h1')) = 𝟙 _ :=
        CategoryTheory.Functor.map_id _ _
      rw [hfactor]
      exact (Category.id_comp _).trans happ.symm
    apply EtaleSiteHom.ext_α
    · ext B x
      exact congrArg Sigma.fst (hpair B x)
    · intro B x
      simp only [hαa]
      have hαheq : a'.α B x ≍ αpt B x := (Sigma.ext_iff.1 (hpair B x)).2
      have hhomheq : (a'.α B x).hom ≍ (αpt B x).hom := by
        congr
        exact congrArg Sigma.fst (hpair B x)
      exact hhomheq

end HodgeAtoms.Stack
