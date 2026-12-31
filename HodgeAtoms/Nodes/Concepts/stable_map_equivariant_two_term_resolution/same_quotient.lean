module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree

public section
universe u
open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The free module with basis `I` on `X`. -/
local notation3 "fr[" X ", " I "]" => SheafOfModules.free (R := Scheme.ringCatSheaf X) I
/-- The identification of the pullback of the free module with the free module. -/
local notation3 "pf[" f ", " I "]" =>
  SheafOfModules.pullbackObjFreeIso (Scheme.Hom.toRingCatSheafHom f) I

/-- The pullbacks of a quotient of the free module along two maps are isomorphic as quotients of
the free module. -/
def SameQuotient {H T : Scheme.{u}} (a b : T ⟶ H) {I : Type u} {E : H.Modules}
    (π : fr[H, I] ⟶ E) : Prop :=
  ∃ θ : (Scheme.Modules.pullback a).obj E ≅ (Scheme.Modules.pullback b).obj E,
    pf[a, I].inv ≫ (Scheme.Modules.pullback a).map π ≫ θ.hom =
      pf[b, I].inv ≫ (Scheme.Modules.pullback b).map π

/-- Two pullbacks of a quotient agree exactly when an isomorphism of the pulled back modules is
compatible with the maps from the free module. -/
theorem sameQuotient_iff {H T : Scheme.{u}} (a b : T ⟶ H) {I : Type u} {E : H.Modules}
    (π : fr[H, I] ⟶ E) : SameQuotient a b π ↔
      ∃ θ : (Scheme.Modules.pullback a).obj E ≅ (Scheme.Modules.pullback b).obj E,
        pf[a, I].inv ≫ (Scheme.Modules.pullback a).map π ≫ θ.hom =
          pf[b, I].inv ≫ (Scheme.Modules.pullback b).map π := Iff.rfl

/-- The inverse of the identification of free modules commutes with maps of bases. -/
theorem freeIso_inv_naturality {H T : Scheme.{u}} (a : T ⟶ H) {I J : Type u} (σ : J → I) :
    SheafOfModules.freeMap σ ≫ pf[a, I].inv =
      pf[a, J].inv ≫ (Scheme.Modules.pullback a).map (SheafOfModules.freeMap σ) := by
  refine (Iso.comp_inv_eq pf[a, I]).mpr ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact (Iso.eq_inv_comp pf[a, J]).mpr
    (SheafOfModules.pullbackObjFreeIso_hom_naturality a.toRingCatSheafHom σ).symm

/-- One half of the comparison on a direct summand. -/
theorem summand_comp {C : Type*} [Category C] {FA FB FI Fa Fb Ea Eb Eb' : C}
    (ia : FI ⟶ Fa) (ib : FI ⟶ Fb) (m : FA ⟶ FI) (m' : FA ⟶ FB) (mb : FB ⟶ Fb)
    (πa : Fa ⟶ Ea) (πb : Fb ⟶ Eb) (θ : Ea ⟶ Eb) (pb : Eb ⟶ Eb') (πb' : FB ⟶ Eb')
    (ιb : Eb' ⟶ Eb) (hs : ιb ≫ pb = 𝟙 _) (hθ : ia ≫ πa ≫ θ = ib ≫ πb)
    (hm : m ≫ ib = m' ≫ mb) (hb : mb ≫ πb = πb' ≫ ιb) :
    (m ≫ ia ≫ πa) ≫ θ ≫ pb = m' ≫ πb' := by
  calc (m ≫ ia ≫ πa) ≫ θ ≫ pb = m ≫ (ia ≫ πa ≫ θ) ≫ pb := by simp only [Category.assoc]
    _ = (m ≫ ib) ≫ πb ≫ pb := by rw [hθ]; simp only [Category.assoc]
    _ = m' ≫ (mb ≫ πb) ≫ pb := by rw [hm]; simp only [Category.assoc]
    _ = m' ≫ πb' := by rw [hb, Category.assoc, hs, Category.comp_id]

/-- If the pullbacks of a quotient along two maps agree, so do the pullbacks of every quotient
which is a direct summand of it, compatibly with a map of the bases. -/
theorem SameQuotient.summand {H T : Scheme.{u}} {a b : T ⟶ H} {I J : Type u} {E E' : H.Modules}
    {π : fr[H, I] ⟶ E} (h : SameQuotient a b π) (π' : fr[H, J] ⟶ E') [hπ' : Epi π'] (σ : J → I)
    (ι : E' ⟶ E) (p : E ⟶ E') (hp : ι ≫ p = 𝟙 E')
    (hσ : SheafOfModules.freeMap σ ≫ π = π' ≫ ι) : SameQuotient a b π' := by
  obtain ⟨θ, hθ⟩ := h
  have hθ' : pf[b, I].inv ≫ (Scheme.Modules.pullback b).map π ≫ θ.inv =
      pf[a, I].inv ≫ (Scheme.Modules.pullback a).map π := by
    refine (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq θ).mpr ?_)
    exact hθ.symm.trans (Category.assoc _ _ _).symm
  have ha := ((Scheme.Modules.pullback a).map_comp _ _).symm.trans
    ((congrArg (Scheme.Modules.pullback a).map hσ).trans ((Scheme.Modules.pullback a).map_comp _ _))
  have hb := ((Scheme.Modules.pullback b).map_comp _ _).symm.trans
    ((congrArg (Scheme.Modules.pullback b).map hσ).trans ((Scheme.Modules.pullback b).map_comp _ _))
  have hpa : (Scheme.Modules.pullback a).map ι ≫ (Scheme.Modules.pullback a).map p = 𝟙 _ :=
    ((Scheme.Modules.pullback a).map_comp _ _).symm.trans
      ((congrArg (Scheme.Modules.pullback a).map hp).trans ((Scheme.Modules.pullback a).map_id _))
  have hpb : (Scheme.Modules.pullback b).map ι ≫ (Scheme.Modules.pullback b).map p = 𝟙 _ :=
    ((Scheme.Modules.pullback b).map_comp _ _).symm.trans
      ((congrArg (Scheme.Modules.pullback b).map hp).trans ((Scheme.Modules.pullback b).map_id _))
  let f := (Scheme.Modules.pullback a).map ι ≫ θ.hom ≫ (Scheme.Modules.pullback b).map p
  let g := (Scheme.Modules.pullback b).map ι ≫ θ.inv ≫ (Scheme.Modules.pullback a).map p
  let qa := pf[a, J].inv ≫ (Scheme.Modules.pullback a).map π'
  let qb := pf[b, J].inv ≫ (Scheme.Modules.pullback b).map π'
  have ea : qa ≫ (Scheme.Modules.pullback a).map ι = SheafOfModules.freeMap σ ≫ pf[a, I].inv ≫
      (Scheme.Modules.pullback a).map π := by
    refine (Category.assoc _ _ _).trans ((congrArg (fun k => pf[a, J].inv ≫ k) ha.symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    exact congrArg (fun k => k ≫ (Scheme.Modules.pullback a).map π) (freeIso_inv_naturality a σ).symm
  have eb : qb ≫ (Scheme.Modules.pullback b).map ι = SheafOfModules.freeMap σ ≫ pf[b, I].inv ≫
      (Scheme.Modules.pullback b).map π := by
    refine (Category.assoc _ _ _).trans ((congrArg (fun k => pf[b, J].inv ≫ k) hb.symm).trans ?_)
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    exact congrArg (fun k => k ≫ (Scheme.Modules.pullback b).map π) (freeIso_inv_naturality b σ).symm
  have hf : qa ≫ f = qb := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (fun k => k ≫ _) ea).trans ?_)
    exact summand_comp _ _ _ _ _ _ _ _ _ _ _ hpb hθ (freeIso_inv_naturality b σ) hb
  have hg : qb ≫ g = qa := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (fun k => k ≫ _) eb).trans ?_)
    exact summand_comp _ _ _ _ _ _ _ _ _ _ _ hpa hθ' (freeIso_inv_naturality a σ) ha
  have hπ : @Epi H.Modules _ _ _ π' := hπ'
  have ma : Epi ((Scheme.Modules.pullback a).map π') :=
    have := Functor.preservesEpimorphisms_of_adjunction
      (Scheme.Modules.pullbackPushforwardAdjunction a)
    Functor.map_epi _ _
  have qae : Epi qa := epi_comp' (inferInstanceAs (Epi pf[a, J].inv)) ma
  have mb : Epi ((Scheme.Modules.pullback b).map π') :=
    have := Functor.preservesEpimorphisms_of_adjunction
      (Scheme.Modules.pullbackPushforwardAdjunction b)
    Functor.map_epi _ _
  have qbe : Epi qb := epi_comp' (inferInstanceAs (Epi pf[b, J].inv)) mb
  refine ⟨⟨f, g, ?_, ?_⟩, (Category.assoc _ _ _).symm.trans hf⟩
  · exact (cancel_epi qa).mp ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun k => k ≫ g) hf).trans (hg.trans (Category.comp_id _).symm)))
  · exact (cancel_epi qb).mp ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun k => k ≫ f) hg).trans (hf.trans (Category.comp_id _).symm)))

end HodgeAtoms.Stack
