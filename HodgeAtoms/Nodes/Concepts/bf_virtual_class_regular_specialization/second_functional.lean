module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.functional_square
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_symbols
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
open HodgeAtoms.doubleExtRees
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_secondFunctional {U P T H : Scheme.{0}} [IsAffine P]
    (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i] (h : H ⟶ P)
    (y : T ⟶ H) (l : T ⟶ U) (hy : y ≫ h = l ≫ i)
    {F : Type} [CommRing F] (ν : Γ(T, ⊤) ≃+* F) (M : Ideal Γ(H, ⊤)) :
    let L := RingHom.ker (pullback.fst h i).appTop.hom
    ∀ x : doubleExtRees M L →+* F, x (u M L) = 0 → x (v M L) = 0 →
      x.comp (algebraMap _ _) = ν.toRingHom.comp y.appTop.hom →
      ∃ u : Γ(i.conormal.obj, ⊤) →ₛₗ[l.appTop.hom] Γ(T, ⊤),
        ∀ {V Q : Scheme.{0}} [IsAffine Q] (j : V ⟶ Q) [AlgebraicGeometry.IsClosedImmersion j]
          (a : P ⟶ Q) (b : U ⟶ V) (sq : i ≫ a = b ≫ j)
          (J : Ideal Γ(Q, ⊤)) (ψ : doubleExtRees J (RingHom.ker j.appTop.hom) →+* doubleExtRees M L),
          (∀ w d, (ψ w).val.coeff d = (h ≫ a).appTop (w.val.coeff d)) →
          ∀ (r : Γ(j.ker.sheaf, ⊤)) (w : doubleExtRees J (RingHom.ker j.appTop.hom)),
            w.val = AddMonoidAlgebra.single (0,1) (show Γ(Q, ⊤) from j.ker.sheafι.app ⊤ r) →
            ν (u (Scheme.Modules.Hom.app (conormalSquareMap sq) ⊤
              (b.pullbackSections j.conormal.obj ⊤
                (Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
                  (j.pullbackSections j.ker.sheaf ⊤ r))))) = x (ψ w) := by
  intro L x hu hv hx
  obtain ⟨_,w,_,hw,_,ev⟩ := regularSpecialization_reesSymbols M L x hu hv
  let I := i.ker.ideal ⟨⊤,isAffineOpen_top P⟩
  have hf : I ≤ L.comap h.appTop.hom := by
    unfold I
    rw [← i.ker_appTop_eq_ideal_ker]
    intro r hr
    change (pullback.fst h i ≫ h).appTop r = 0
    rw [pullback.condition]
    change (pullback.snd h i).appTop (i.appTop r) = 0
    rw [show i.appTop r = 0 from hr,map_zero]
  let W := ν.symm.toRingHom.comp (w.comp (Ideal.AssociatedGraded.map h.appTop.hom hf))
  have eW : W.comp (algebraMap Γ(P, ⊤) _) = (l ≫ i).appTop.hom := by
    ext r
    rw [← hy]
    change ν.symm (w (Ideal.AssociatedGraded.map h.appTop.hom hf (algebraMap Γ(P, ⊤) _ r))) =
      y.appTop (h.appTop r)
    rw [Ideal.AssociatedGraded.map_algebraMap]
    exact ν.symm_apply_eq.mpr (DFunLike.congr_fun (hw.trans hx) _)
  obtain ⟨f,hf'⟩ := regularSpecialization_functionalSquare i l W eW
  refine ⟨f,?_⟩
  intro V Q _ j _ a b sq J ψ cψ r z hz
  obtain ⟨hr,he⟩ := hf' j a b sq r
  rw [he]
  unfold W
  simp only [RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
    ν.apply_symm_apply]
  refine (congrArg w (Ideal.AssociatedGraded.map_mk h.appTop.hom hf (n := 1) ⟨_,hr⟩)).trans ?_
  apply ev
  ext d : 2
  rw [cψ,hz]
  by_cases h : (0,1) = d
  · subst d
    simp only [AddMonoidAlgebra.coeff_single,Finsupp.single_eq_same]
    rfl
  · simp [AddMonoidAlgebra.coeff_single,h]
end HodgeAtoms.Stack
