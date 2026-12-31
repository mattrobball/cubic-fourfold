module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_fibre_naturality
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product_public.chartFibreFst
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

/-! # The first projection of the fibre product of two charts is étale -/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For charts `(V₁, v₁)`, `(V₂, v₂)` of a pseudofunctor `X` on schemes whose fibre product
presheaf `W` is an algebraic space, the first projection `W ⟶ V₁` is an étale morphism of
algebraic spaces: it is a base change of the étale chart map `v₂`. -/
@[blueprint "def.stack_layer.users.relative_duality.chart_fibre_fst_etale"]
theorem chartFibreFst_isEtale {X : SchPseudofunctor.{u}} (U₁ U₂ : AlgebraicSpaceEtaleObject X)
    (hW : IsAlgebraicSpace (chartFibrePresheaf U₁ U₂)) :
    IsEtaleSpaceHom (V' := ⟨chartFibrePresheaf U₁ U₂, hW⟩) (V := U₁.V)
      (ObjectProperty.homMk (chartFibreFst U₁ U₂)) := by
  rw [isEtaleSpaceHom_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro T
    exact inferInstance
  · intro T
    exact inferInstance
  · intro T t
    have hf_eq :
        (ObjectProperty.homMk (chartFibreFst U₁ U₂) :
          (⟨chartFibrePresheaf U₁ U₂, hW⟩ : AlgSpace.{u}) ⟶ U₁.V).hom
        = chartFibreFst U₁ U₂ := rfl
    obtain ⟨S, hS⟩ := U₂.isEtale.2.2 T (t.vcomp U₁.v)
    rw [hf_eq]
    let f0 : (ofAlgSpace (⟨chartFibrePresheaf U₁ U₂, hW⟩ : AlgSpace.{u})).toSchPseudofunctor ⟶
        (ofAlgSpace U₁.V).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (chartFibreFst U₁ U₂)
    let Φ : ∀ b : Scheme.{u}ᵒᵖ,
        Limits.CategoricalPullback (U₂.v.app ⟨b⟩).toFunctor ((t.vcomp U₁.v).app ⟨b⟩).toFunctor ⥤
          Limits.CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      fun b =>
        { obj := fun q =>
            let w : (chartFibrePresheaf U₁ U₂).obj b :=
              ⟨Discrete.mk (pt U₁.V.obj ((t.app ⟨b⟩).toFunctor.obj q.snd)),
                Discrete.mk (pt U₂.V.obj q.fst), q.iso.symm⟩
            (⟨ULift.up (Discrete.mk w), q.snd, Iso.refl _⟩ :
              CategoricalPullback
                ((HodgeAtoms.Stack.ofPresheafHom
                  (chartFibreFst U₁ U₂)).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
          map := fun {x y} m =>
            { fst := ⟨by
                have Ey := hom_eq U₂.V.obj m.fst
                have Eτ := hom_eq (yoneda.obj T) m.snd
                have hsc : x.snd = y.snd := by
                  have eta_x : x.snd =
                      ULift.up (Discrete.mk (pt (yoneda.obj T) x.snd)) := rfl
                  have eta_y : y.snd =
                      ULift.up (Discrete.mk (pt (yoneda.obj T) y.snd)) := rfl
                  rw [eta_x, eta_y, Eτ]
                have Et1 : pt U₁.V.obj ((t.app ⟨b⟩).toFunctor.obj x.snd) =
                    pt U₁.V.obj ((t.app ⟨b⟩).toFunctor.obj y.snd) :=
                  congrArg (pt U₁.V.obj)
                    (congrArg ((t.app ⟨b⟩).toFunctor.obj) hsc)
                apply categoricalPullback_small_eq_of_hom
                refine ⟨⟨Et1⟩, ⟨Ey⟩, ?_⟩
                have e1 : (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b⟩).toFunctor).map
                      (⟨Et1⟩ : Discrete.mk (pt U₁.V.obj ((t.app ⟨b⟩).toFunctor.obj x.snd)) ⟶
                        Discrete.mk (pt U₁.V.obj ((t.app ⟨b⟩).toFunctor.obj y.snd))) =
                    ((t.vcomp U₁.v).app ⟨b⟩).toFunctor.map m.snd := by
                  have hleft : (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b⟩).toFunctor).map
                        (⟨Et1⟩ : Discrete.mk (pt U₁.V.obj ((t.app ⟨b⟩).toFunctor.obj x.snd)) ⟶
                          Discrete.mk (pt U₁.V.obj ((t.app ⟨b⟩).toFunctor.obj y.snd))) =
                      (U₁.v.app ⟨b⟩).toFunctor.map (CategoryTheory.ULift.upFunctor.map
                        (⟨Et1⟩ : Discrete.mk (pt U₁.V.obj ((t.app ⟨b⟩).toFunctor.obj x.snd)) ⟶
                          Discrete.mk (pt U₁.V.obj ((t.app ⟨b⟩).toFunctor.obj y.snd)))) := rfl
                  have hright : ((t.vcomp U₁.v).app ⟨b⟩).toFunctor.map m.snd =
                      (U₁.v.app ⟨b⟩).toFunctor.map ((t.app ⟨b⟩).toFunctor.map m.snd) := rfl
                  have hinner : CategoryTheory.ULift.upFunctor.map
                        (⟨Et1⟩ : Discrete.mk (pt U₁.V.obj ((t.app ⟨b⟩).toFunctor.obj x.snd)) ⟶
                          Discrete.mk (pt U₁.V.obj ((t.app ⟨b⟩).toFunctor.obj y.snd))) =
                      (t.app ⟨b⟩).toFunctor.map m.snd := Discrete.hom_eq
                  rw [hleft, hright]
                  exact congrArg _ hinner
                have e2 : (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b⟩).toFunctor).map
                      (⟨Ey⟩ : Discrete.mk (pt U₂.V.obj x.fst) ⟶
                        Discrete.mk (pt U₂.V.obj y.fst)) =
                    (U₂.v.app ⟨b⟩).toFunctor.map m.fst := by
                  have hleft2 : (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b⟩).toFunctor).map
                        (⟨Ey⟩ : Discrete.mk (pt U₂.V.obj x.fst) ⟶
                          Discrete.mk (pt U₂.V.obj y.fst)) =
                      (U₂.v.app ⟨b⟩).toFunctor.map (CategoryTheory.ULift.upFunctor.map
                        (⟨Ey⟩ : Discrete.mk (pt U₂.V.obj x.fst) ⟶
                          Discrete.mk (pt U₂.V.obj y.fst))) := rfl
                  have hinner2 : CategoryTheory.ULift.upFunctor.map
                        (⟨Ey⟩ : Discrete.mk (pt U₂.V.obj x.fst) ⟶
                          Discrete.mk (pt U₂.V.obj y.fst)) =
                      m.fst := Discrete.hom_eq
                  rw [hleft2]
                  exact congrArg _ hinner2
                rw [e1, e2]
                have hm := m.w
                show ((t.vcomp U₁.v).app ⟨b⟩).toFunctor.map m.snd ≫
                      (y.iso.symm.hom) =
                    (x.iso.symm.hom) ≫
                      (U₂.v.app ⟨b⟩).toFunctor.map m.fst
                refine (cancel_epi x.iso.hom).mp ?_
                have hleft_eq : x.iso.hom ≫
                      (((t.vcomp U₁.v).app ⟨b⟩).toFunctor.map m.snd ≫
                        (y.iso.symm.hom)) =
                    (U₂.v.app ⟨b⟩).toFunctor.map m.fst := by
                  erw [← Category.assoc, ← hm]
                  simp
                have hright_eq : x.iso.hom ≫
                      ((x.iso.symm.hom) ≫
                        (U₂.v.app ⟨b⟩).toFunctor.map m.fst) =
                    (U₂.v.app ⟨b⟩).toFunctor.map m.fst := by
                  simp
                rw [hleft_eq, hright_eq]⟩
              snd := m.snd
              w := Discrete.hom_eq }
          map_id := fun x => CategoricalPullback.hom_ext Discrete.hom_eq Discrete.hom_eq
          map_comp := fun {x y z} k l => CategoricalPullback.hom_ext Discrete.hom_eq Discrete.hom_eq }
    let Ψ : ∀ b : Scheme.{u}ᵒᵖ,
        Limits.CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor ⥤
          Limits.CategoricalPullback (U₂.v.app ⟨b⟩).toFunctor ((t.vcomp U₁.v).app ⟨b⟩).toFunctor :=
      fun b =>
        { obj := fun y =>
            let w := pt (chartFibrePresheaf U₁ U₂) y.fst
            have H : w.fst.as = pt U₁.V.obj ((t.app ⟨b⟩).toFunctor.obj y.snd) :=
              hom_eq U₁.V.obj y.iso.hom
            (⟨ULift.up (Discrete.mk w.snd.as), y.snd,
              w.iso.symm ≪≫ eqToIso (congrArg ((U₁.v.app ⟨b⟩).toFunctor.obj)
                (congrArg (fun p => ULift.up (Discrete.mk p)) H))⟩ :
              CategoricalPullback (U₂.v.app ⟨b⟩).toFunctor ((t.vcomp U₁.v).app ⟨b⟩).toFunctor)
          map := fun {y₁ y₂} k =>
            { fst := ⟨congrArg (fun w : (chartFibrePresheaf U₁ U₂).obj b => w.snd.as)
                (hom_eq (chartFibrePresheaf U₁ U₂) k.fst)⟩
              snd := k.snd
              w := by
                rcases y₁ with ⟨⟨⟨w₁⟩⟩, ⟨⟨τ₁⟩⟩, j₁⟩
                rcases y₂ with ⟨⟨⟨w₂⟩⟩, ⟨⟨τ₂⟩⟩, j₂⟩
                have Ew : w₁ = w₂ := hom_eq _ k.fst
                have Eτ : τ₁ = τ₂ := hom_eq _ k.snd
                subst Ew
                subst Eτ
                have hkf : k.fst = 𝟙 _ := Discrete.hom_eq
                have hks : k.snd = 𝟙 _ := Discrete.hom_eq
                have hj : j₁ = j₂ := by
                  apply Iso.ext
                  have hk := k.w
                  rw [hkf, hks, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                    Category.id_comp, Category.comp_id] at hk
                  exact hk.symm
                subst hj
                show (U₂.v.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ _ = _ ≫
                  ((t.vcomp U₁.v).app ⟨b⟩).toFunctor.map (𝟙 _)
                rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                  Category.id_comp, Category.comp_id] }
          map_id := fun y => CategoricalPullback.hom_ext Discrete.hom_eq Discrete.hom_eq
          map_comp := fun {y₁ y₂ y₃} k₁ k₂ => CategoricalPullback.hom_ext Discrete.hom_eq Discrete.hom_eq }
    have hΦEquiv : ∀ b : Scheme.{u}ᵒᵖ, (Φ b).IsEquivalence := fun b => by
      refine Functor.IsEquivalence.mk' (Ψ b) ?_ ?_
      · refine NatIso.ofComponents (fun x => CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_) ?_
        · erw [Iso.refl_hom, Iso.refl_hom, CategoryTheory.Functor.map_id,
            CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
          show x.iso.hom ≫ (𝟙 _) = x.iso.hom
          rw [Category.comp_id]
        · intro x y k
          exact CategoricalPullback.hom_ext Discrete.hom_eq Discrete.hom_eq
      · refine NatIso.ofComponents (fun y => CategoricalPullback.mkIso
          (eqToIso (congrArg (fun w : (chartFibrePresheaf U₁ U₂).obj b =>
            ULift.up (Discrete.mk w)) (by
            rcases y with ⟨⟨⟨w⟩⟩, ⟨⟨τ⟩⟩, j⟩
            rcases w with ⟨⟨x1⟩, ⟨x2⟩, e⟩
            have H : x1 = pt U₁.V.obj ((t.app ⟨b⟩).toFunctor.obj (ULift.up (Discrete.mk τ))) :=
              hom_eq U₁.V.obj j.hom
            apply categoricalPullback_small_eq_of_hom
            refine ⟨⟨H.symm⟩, ⟨rfl⟩, ?_⟩
            subst H
            erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
              Category.id_comp, Category.comp_id]
            simp only [Ψ]
            erw [Iso.trans_symm, Iso.trans_hom, eqToIso_refl]
            erw [Iso.refl_symm, Iso.refl_hom]
            erw [Category.id_comp]
            rfl))) (Iso.refl _) ?_) ?_
        · exact Discrete.hom_eq
        · intro y₁ y₂ k
          exact CategoricalPullback.hom_ext Discrete.hom_eq Discrete.hom_eq
    have hΦNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (U₂.v) (t.vcomp U₁.v) u ⋙ Φ b' ≅
          Φ b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t u := fun {b b'} u =>
      Classical.choice (chartFibreFstFibreNat U₁ U₂ hW T t u)
    let Q : SpaceRep f0 t :=
      { space := S.space
        isAlgebraicSpace := S.isAlgebraicSpace
        equiv := fun b => S.equiv b ⋙ Φ b
        isEquivalence := fun b => by
          letI := S.isEquivalence b
          letI := hΦEquiv b
          exact inferInstance
        naturality := fun {b b'} u =>
          (Functor.associator _ _ _).symm ≪≫
            Functor.isoWhiskerRight (S.naturality u) (Φ b') ≪≫
            Functor.associator _ _ _ ≪≫
            Functor.isoWhiskerLeft (S.equiv b) (hΦNat u) ≪≫
            (Functor.associator _ _ _).symm }
    refine ⟨Q, ?_⟩
    have hto : Q.toBase = S.toBase := by
      ext b x
      rfl
    rw [hto]
    exact hS

end HodgeAtoms.Stack
