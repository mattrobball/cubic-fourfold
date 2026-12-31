module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_universe
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback_universe

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- The pullback congruence isomorphism on `InvertibleSheaf` along equal scheme maps. -/
noncomputable def invertiblePullbackCongr {T' T : Scheme.{u}} {f g : T' ⟶ T} (h : f = g)
    (L : InvertibleSheaf T) :
    (InvertibleSheaf.pullback f).obj L ≅ (InvertibleSheaf.pullback g).obj L :=
  ObjectProperty.isoMk _
    (eqToIso (InvertibleSheaf.pullback_obj_obj f L) ≪≫
      (Scheme.Modules.pullbackCongr h).app L.obj ≪≫
      (eqToIso (InvertibleSheaf.pullback_obj_obj g L)).symm)

lemma invertiblePullbackCongr_hom_hom {T' T : Scheme.{u}} {f g : T' ⟶ T}
    (h : f = g) (L : InvertibleSheaf T) :
    (invertiblePullbackCongr h L).hom.hom =
      (eqToIso (InvertibleSheaf.pullback_obj_obj f L) ≪≫
        (Scheme.Modules.pullbackCongr h).app L.obj ≪≫
        (eqToIso (InvertibleSheaf.pullback_obj_obj g L)).symm).hom := by
  rfl

/-- Associativity of `Scheme.Modules.pullbackComp` in inverse form. -/
lemma schemeModules_pullbackComp_assoc_inv {W X Y Z : Scheme.{u}}
    (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullbackCongr (Category.assoc a b c)).inv.app M ≫
      (Scheme.Modules.pullbackComp (a ≫ b) c).inv.app M ≫
      (Scheme.Modules.pullbackComp a b).inv.app ((Scheme.Modules.pullback c).obj M) =
    (Scheme.Modules.pullbackComp a (b ≫ c)).inv.app M ≫
      (Scheme.Modules.pullback a).map ((Scheme.Modules.pullbackComp b c).inv.app M) := by
  have key := congrArg (fun z => z.app M)
    (Scheme.Modules.pseudofunctor_associativity a b c)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp] at key
  rw [← cancel_mono ((Scheme.Modules.pullbackComp a b).hom.app
        ((Scheme.Modules.pullback c).obj M) ≫
      (Scheme.Modules.pullbackComp (a ≫ b) c).hom.app M)]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [key]
  rfl

/-- Prism coherence of `Scheme.Modules.pullbackComp` and `Scheme.Modules.pullbackCongr`
for a commutative cube face `f₂ ≫ f₁ = f₁₂`, `f₁ ≫ π = π' ≫ g`, `f₂ ≫ π' = π'' ≫ h`,
`f₁₂ ≫ π = π'' ≫ (h ≫ g)`. -/
lemma schemeModules_pullbackPrism
    {P'' P' P T'' T' T : Scheme.{u}}
    (f₂ : P'' ⟶ P') (f₁ : P' ⟶ P) (f₁₂ : P'' ⟶ P)
    (π : P ⟶ T) (π' : P' ⟶ T') (π'' : P'' ⟶ T'')
    (h : T'' ⟶ T') (g : T' ⟶ T)
    (hf : f₂ ≫ f₁ = f₁₂)
    (hsq₁ : f₁ ≫ π = π' ≫ g)
    (hsq₂ : f₂ ≫ π' = π'' ≫ h)
    (hsq₁₂ : f₁₂ ≫ π = π'' ≫ (h ≫ g))
    (M : T.Modules) :
    (Scheme.Modules.pullbackComp π'' (h ≫ g)).hom.app M ≫
      (Scheme.Modules.pullbackCongr hsq₁₂.symm).hom.app M ≫
      (Scheme.Modules.pullbackComp f₁₂ π).inv.app M ≫
      (Scheme.Modules.pullbackCongr hf.symm).hom.app ((Scheme.Modules.pullback π).obj M) ≫
      (Scheme.Modules.pullbackComp f₂ f₁).inv.app ((Scheme.Modules.pullback π).obj M) =
    (Scheme.Modules.pullback π'').map ((Scheme.Modules.pullbackComp h g).inv.app M) ≫
      (Scheme.Modules.pullbackComp π'' h).hom.app ((Scheme.Modules.pullback g).obj M) ≫
      (Scheme.Modules.pullbackCongr hsq₂.symm).hom.app ((Scheme.Modules.pullback g).obj M) ≫
      (Scheme.Modules.pullbackComp f₂ π').inv.app ((Scheme.Modules.pullback g).obj M) ≫
      (Scheme.Modules.pullback f₂).map ((Scheme.Modules.pullbackComp π' g).hom.app M) ≫
      (Scheme.Modules.pullback f₂).map ((Scheme.Modules.pullbackCongr hsq₁.symm).hom.app M) ≫
      (Scheme.Modules.pullback f₂).map ((Scheme.Modules.pullbackComp f₁ π).inv.app M) := by
  subst hf
  have ha1 := schemeModules_pullbackComp_assoc_inv π'' h g M
  have ha2 := schemeModules_pullbackComp_assoc_inv f₂ f₁ π M
  have ha3 := schemeModules_pullbackComp_assoc_inv f₂ π' g M
  have hc : ∀ {A B : Scheme.{u}} {p q : A ⟶ B} (hpq : p = q) (N : B.Modules),
      (Scheme.Modules.pullbackCongr hpq).hom.app N = eqToHom (by rw [hpq]) := by
    intro A B p q hpq N; subst hpq; simp [Scheme.Modules.pullbackCongr]
  have hci : ∀ {A B : Scheme.{u}} {p q : A ⟶ B} (hpq : p = q) (N : B.Modules),
      (Scheme.Modules.pullbackCongr hpq).inv.app N = eqToHom (by rw [hpq]) := by
    intro A B p q hpq N; subst hpq; simp [Scheme.Modules.pullbackCongr]
  have hL : ∀ {A B C : Scheme.{u}} {p₁ p₂ : A ⟶ B} (hp : p₁ = p₂) (q : B ⟶ C)
      (N : C.Modules),
      (Scheme.Modules.pullbackCongr (congrArg (· ≫ q) hp)).hom.app N ≫
        (Scheme.Modules.pullbackComp p₂ q).inv.app N =
      (Scheme.Modules.pullbackComp p₁ q).inv.app N ≫
        (Scheme.Modules.pullbackCongr hp).hom.app ((Scheme.Modules.pullback q).obj N) := by
    intro A B C p₁ p₂ hp q N
    rw [← cancel_mono ((Scheme.Modules.pullbackComp p₂ q).hom.app N)]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    rw [Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app hp q N,
      hc (congrArg (· ≫ q) hp) N, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  have hR : ∀ {A B C : Scheme.{u}} (p : A ⟶ B) {q₁ q₂ : B ⟶ C} (hq : q₁ = q₂)
      (N : C.Modules),
      (Scheme.Modules.pullbackCongr (congrArg (p ≫ ·) hq)).hom.app N ≫
        (Scheme.Modules.pullbackComp p q₂).inv.app N =
      (Scheme.Modules.pullbackComp p q₁).inv.app N ≫
        (Scheme.Modules.pullback p).map ((Scheme.Modules.pullbackCongr hq).hom.app N) := by
    intro A B C p q₁ q₂ hq N
    rw [hc (congrArg (p ≫ ·) hq) N]
    exact (Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app
      p hq N).symm
  have hstepL : (Scheme.Modules.pullbackComp (f₂ ≫ f₁) π).inv.app M ≫
        (Scheme.Modules.pullbackComp f₂ f₁).inv.app ((Scheme.Modules.pullback π).obj M) =
      (Scheme.Modules.pullbackCongr (Category.assoc f₂ f₁ π)).hom.app M ≫
        (Scheme.Modules.pullbackComp f₂ (f₁ ≫ π)).inv.app M ≫
        (Scheme.Modules.pullback f₂).map ((Scheme.Modules.pullbackComp f₁ π).inv.app M) := by
    rw [← cancel_epi ((Scheme.Modules.pullbackCongr (Category.assoc f₂ f₁ π)).inv.app M)]
    simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
    simpa only [Category.assoc] using ha2
  have hstep3 : (Scheme.Modules.pullbackComp (f₂ ≫ π') g).inv.app M ≫
        (Scheme.Modules.pullbackComp f₂ π').inv.app ((Scheme.Modules.pullback g).obj M) =
      (Scheme.Modules.pullbackCongr (Category.assoc f₂ π' g)).hom.app M ≫
        (Scheme.Modules.pullbackComp f₂ (π' ≫ g)).inv.app M ≫
        (Scheme.Modules.pullback f₂).map ((Scheme.Modules.pullbackComp π' g).inv.app M) := by
    rw [← cancel_epi ((Scheme.Modules.pullbackCongr (Category.assoc f₂ π' g)).inv.app M)]
    simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
    simpa only [Category.assoc] using ha3
  rw [← cancel_epi ((Scheme.Modules.pullbackComp π'' (h ≫ g)).inv.app M)]
  simp only [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  rw [show (Scheme.Modules.pullbackCongr (rfl : f₂ ≫ f₁ = f₂ ≫ f₁)).hom.app
      ((Scheme.Modules.pullback π).obj M) = 𝟙 _ by simp [Scheme.Modules.pullbackCongr]]
  simp only [Category.assoc]
  rw [show (𝟙 ((Scheme.Modules.pullback (f₂ ≫ f₁)).obj ((Scheme.Modules.pullback π).obj M))) ≫
        (Scheme.Modules.pullbackComp f₂ f₁).inv.app ((Scheme.Modules.pullback π).obj M) =
      (Scheme.Modules.pullbackComp f₂ f₁).inv.app ((Scheme.Modules.pullback π).obj M) from
      Category.id_comp _]
  rw [hstepL]
  have hha1 : (Scheme.Modules.pullbackComp π'' (h ≫ g)).inv.app M ≫
        (Scheme.Modules.pullback π'').map ((Scheme.Modules.pullbackComp h g).inv.app M) ≫
        (Scheme.Modules.pullbackComp π'' h).hom.app ((Scheme.Modules.pullback g).obj M) =
      (Scheme.Modules.pullbackCongr (Category.assoc π'' h g)).inv.app M ≫
        (Scheme.Modules.pullbackComp (π'' ≫ h) g).inv.app M := by
    calc (Scheme.Modules.pullbackComp π'' (h ≫ g)).inv.app M ≫
            (Scheme.Modules.pullback π'').map ((Scheme.Modules.pullbackComp h g).inv.app M) ≫
            (Scheme.Modules.pullbackComp π'' h).hom.app ((Scheme.Modules.pullback g).obj M)
        = ((Scheme.Modules.pullbackComp π'' (h ≫ g)).inv.app M ≫
            (Scheme.Modules.pullback π'').map ((Scheme.Modules.pullbackComp h g).inv.app M)) ≫
            (Scheme.Modules.pullbackComp π'' h).hom.app ((Scheme.Modules.pullback g).obj M) :=
          (Category.assoc _ _ _).symm
      _ = ((Scheme.Modules.pullbackCongr (Category.assoc π'' h g)).inv.app M ≫
            (Scheme.Modules.pullbackComp (π'' ≫ h) g).inv.app M ≫
            (Scheme.Modules.pullbackComp π'' h).inv.app ((Scheme.Modules.pullback g).obj M)) ≫
            (Scheme.Modules.pullbackComp π'' h).hom.app ((Scheme.Modules.pullback g).obj M) :=
          congrArg (· ≫ _) ha1.symm
      _ = (Scheme.Modules.pullbackCongr (Category.assoc π'' h g)).inv.app M ≫
            (Scheme.Modules.pullbackComp (π'' ≫ h) g).inv.app M := by
          have h1 : (Scheme.Modules.pullbackComp π'' h).inv.app ((Scheme.Modules.pullback g).obj M) ≫
              (Scheme.Modules.pullbackComp π'' h).hom.app ((Scheme.Modules.pullback g).obj M) =
            𝟙 _ := Iso.inv_hom_id_app _ _
          calc ((Scheme.Modules.pullbackCongr (Category.assoc π'' h g)).inv.app M ≫
                  (Scheme.Modules.pullbackComp (π'' ≫ h) g).inv.app M ≫
                  (Scheme.Modules.pullbackComp π'' h).inv.app ((Scheme.Modules.pullback g).obj M)) ≫
                  (Scheme.Modules.pullbackComp π'' h).hom.app ((Scheme.Modules.pullback g).obj M)
              = (Scheme.Modules.pullbackCongr (Category.assoc π'' h g)).inv.app M ≫
                  (Scheme.Modules.pullbackComp (π'' ≫ h) g).inv.app M ≫
                  ((Scheme.Modules.pullbackComp π'' h).inv.app ((Scheme.Modules.pullback g).obj M) ≫
                    (Scheme.Modules.pullbackComp π'' h).hom.app ((Scheme.Modules.pullback g).obj M)) := by
                simp only [Category.assoc]
            _ = (Scheme.Modules.pullbackCongr (Category.assoc π'' h g)).inv.app M ≫
                  (Scheme.Modules.pullbackComp (π'' ≫ h) g).inv.app M ≫ 𝟙 _ := by
                rw [h1]; rfl
            _ = (Scheme.Modules.pullbackCongr (Category.assoc π'' h g)).inv.app M ≫
                  (Scheme.Modules.pullbackComp (π'' ≫ h) g).inv.app M := by
                exact congrArg _ (Category.comp_id _)
  have hha1' := congrArg (fun m => m ≫
      (Scheme.Modules.pullbackCongr hsq₂.symm).hom.app ((Scheme.Modules.pullback g).obj M) ≫
      (Scheme.Modules.pullbackComp f₂ π').inv.app ((Scheme.Modules.pullback g).obj M) ≫
      (Scheme.Modules.pullback f₂).map ((Scheme.Modules.pullbackComp π' g).hom.app M) ≫
      (Scheme.Modules.pullback f₂).map ((Scheme.Modules.pullbackCongr hsq₁.symm).hom.app M) ≫
      (Scheme.Modules.pullback f₂).map ((Scheme.Modules.pullbackComp f₁ π).inv.app M)) hha1
  simp only [Category.assoc] at hha1' ⊢
  rw [hha1']
  rw [← Category.assoc ((Scheme.Modules.pullbackComp (π'' ≫ h) g).inv.app M),
    ← hL hsq₂.symm g M]
  rw [Category.assoc ((Scheme.Modules.pullbackCongr (congrArg (· ≫ g) hsq₂.symm)).hom.app M),
    ← Category.assoc ((Scheme.Modules.pullbackComp (f₂ ≫ π') g).inv.app M), hstep3]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app_assoc]
  rw [← Category.assoc ((Scheme.Modules.pullbackComp f₂ (π' ≫ g)).inv.app M),
    ← hR f₂ hsq₁.symm M]
  have heq : (Scheme.Modules.pullbackCongr hsq₁₂.symm).hom.app M ≫
        (Scheme.Modules.pullbackCongr (Category.assoc f₂ f₁ π)).hom.app M =
      (Scheme.Modules.pullbackCongr (Category.assoc π'' h g)).inv.app M ≫
        (Scheme.Modules.pullbackCongr (congrArg (· ≫ g) hsq₂.symm)).hom.app M ≫
        (Scheme.Modules.pullbackCongr (Category.assoc f₂ π' g)).hom.app M ≫
        (Scheme.Modules.pullbackCongr (congrArg (f₂ ≫ ·) hsq₁.symm)).hom.app M := by
    simp only [hc, hci, eqToHom_trans]
  have heq' := congrArg (fun m => m ≫
      (Scheme.Modules.pullbackComp f₂ (f₁ ≫ π)).inv.app M ≫
      (Scheme.Modules.pullback f₂).map ((Scheme.Modules.pullbackComp f₁ π).inv.app M)) heq
  simpa only [Category.assoc] using heq'


end HodgeAtoms.Stack
