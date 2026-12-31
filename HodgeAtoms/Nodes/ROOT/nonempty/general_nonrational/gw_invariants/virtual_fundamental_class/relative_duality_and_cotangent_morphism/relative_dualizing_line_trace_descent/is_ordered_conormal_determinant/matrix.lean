module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.unitScalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant.wedge

public section

open CategoryTheory AlgebraicGeometry Opposite
open Scheme.Modules (pullback pullbackComp pullbackCongr pullbackObjUnitIso
  pullbackExteriorPowerComparison)
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
local notation "μ[" A ", " y "]" =>
  ((tildeSelf (R := CommRingCat.of A)).inv ≫
    (tilde.functor (CommRingCat.of A)).map (y • 𝟙 (ModuleCat.of A A)) ≫ (tildeSelf (R := CommRingCat.of A)).hom :
      𝟙_ (Spec (CommRingCat.of A)).Modules ⟶ 𝟙_ (Spec (CommRingCat.of A)).Modules)

/-- The identity conjugated by an isomorphism is the identity. -/
theorem conj_id_chase {𝒜 ℬ : Type*} [Category 𝒜] [Category ℬ] (F : 𝒜 ⥤ ℬ) {X : 𝒜} {U : ℬ}
    (e : F.obj X ≅ U) : e.inv ≫ F.map (𝟙 X) ≫ e.hom = 𝟙 U := by
  simp

/-- The values at `1` of the multiplications on the structure sheaf of `Spec B` form a ring map. -/
theorem exists_unitScalar_ringHom (B : Type u) [CommRing B] :
    ∃ β : B →+* Γ(Spec (CommRingCat.of B), ⊤), ∀ b, β b = μ[B, b].val.app (op ⊤)
      (1 : Γ(Spec (CommRingCat.of B), ⊤)) := by
  have h1 : μ[B, (1 : B)] = 𝟙 _ := by
    rw [one_smul]
    exact conj_id_chase (tilde.functor (CommRingCat.of B)) tildeSelf
  have hadd : ∀ y z : B, μ[B, (y + z)] = μ[B, y] + μ[B, z] := fun y z => by
    simpa using unitScalar_sum B (Finset.univ : Finset (Fin 2)) ![y, z]
  have h0 : μ[B, (0 : B)] = 0 := by simpa using hadd 0 0
  let ev : (𝟙_ (Spec (CommRingCat.of B)).Modules ⟶ 𝟙_ (Spec (CommRingCat.of B)).Modules) →
      Γ(Spec (CommRingCat.of B), ⊤) := fun f => f.val.app (op ⊤) (1 : Γ(Spec (CommRingCat.of B), ⊤))
  refine ⟨{ toFun := fun b => μ[B, b].val.app (op ⊤) (1 : Γ(Spec (CommRingCat.of B), ⊤))
            map_one' := ?_, map_mul' := fun y z => ?_, map_zero' := ?_, map_add' := fun y z => ?_ },
    fun b => rfl⟩
  · exact (congrArg ev h1).trans (show ev (𝟙 _) = 1 from rfl)
  · exact (congrArg ev (unitScalar_comp B y z).symm).trans (unitHom_comp_one _ _)
  · exact (congrArg ev h0).trans (show ev 0 = 0 from rfl)
  · exact (congrArg ev (hadd y z)).trans rfl

/-- The diagram chase for the change of the maps to the ideal sheaf under a pullback. -/
theorem pullbackMaps_sum_chase {𝒜 ℬ : Type*} [Category 𝒜] [Category ℬ] [Preadditive 𝒜] [Preadditive ℬ]
    (F : 𝒜 ⥤ ℬ) [F.Additive] {U K : 𝒜} {U' N : ℬ} (n : F.obj U ≅ U') (v : F.obj K ⟶ N) {ι : Type*}
    (s : Finset ι) (y : ι → (U ⟶ U)) (y' : ι → (U' ⟶ U')) (m : ι → (U ⟶ K))
    (h : ∀ l, F.map (y l) ≫ n.hom = n.hom ≫ y' l) :
    n.inv ≫ F.map (∑ l ∈ s, y l ≫ m l) ≫ v = ∑ l ∈ s, y' l ≫ n.inv ≫ F.map (m l) ≫ v := by
  have h' : ∀ l, y' l ≫ n.inv = n.inv ≫ F.map (y l) := fun l => by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, n.hom_inv_id, Category.comp_id]
  rw [Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Functor.map_comp, ← Category.assoc (y' l), h', Category.assoc, Category.assoc]

/-- If the sequence `r` is given by `r₀` and the square matrix `g`, then the ordered frame of the
conormal determinant for `r₀` is the one for `r` multiplied by the determinant of `g`. -/
theorem orderedFrame_matrix
    {C P : Scheme.{u}} (i : C ⟶ P) [IsClosedImmersion i]
    {A : Type u} [CommRing A] {c : ℕ} (r₀ r : Fin c → A) (g : Matrix (Fin c) (Fin c) A)
    (hg : ∀ j, r j = ∑ l, g j l * r₀ l)
    (a : Spec (CommRingCat.of A) ⟶ P) (I : Ideal A)
    (k : Spec (CommRingCat.of (A ⧸ I)) ⟶ C) (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) i a)
    (eE₀ eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _) (hι : Mono ((pullback a).map i.ker.sheafι ≫ (pullbackObjUnitIso a).hom))
    (m₀ m : Fin c → (𝟙_ (Spec (CommRingCat.of A)).Modules ⟶ (pullback a).obj i.ker.sheaf))
    (hm₀ : ∀ j, m₀ j ≫ ((pullback a).map i.ker.sheafι ≫ (pullbackObjUnitIso a).hom) = μ[A, (r₀ j)])
    (hm : ∀ j, m j ≫ ((pullback a).map i.ker.sheafι ≫ (pullbackObjUnitIso a).hom) = μ[A, (r j)])
    (h₀ : (eE₀.inv ≫ (pullbackExteriorPowerComparison k c).app i.conormal.obj).val.app (op ⊤)
          (1 : Γ(Spec (CommRingCat.of (A ⧸ I)), ⊤)) =
        SheafOfModules.exteriorPowerMk ((pullback k).obj i.conormal.obj)
          (R := (Spec (CommRingCat.of (A ⧸ I))).sheaf) (op ⊤)
          (fun j => ((pullbackObjUnitIso (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).inv ≫ (pullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).map (m₀ j) ≫
        ((pullbackComp (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) a).app i.ker.sheaf ≪≫ (pullbackCongr sq.w.symm).app i.ker.sheaf ≪≫ ((pullbackComp k i).app i.ker.sheaf).symm ≪≫ (pullback k).mapIso i.conormalObjIsoPullbackKer.symm).hom).val.app (op ⊤) (1 : Γ(Spec (CommRingCat.of (A ⧸ I)), ⊤))))
    (h : (eE.inv ≫ (pullbackExteriorPowerComparison k c).app i.conormal.obj).val.app (op ⊤)
          (1 : Γ(Spec (CommRingCat.of (A ⧸ I)), ⊤)) =
        SheafOfModules.exteriorPowerMk ((pullback k).obj i.conormal.obj)
          (R := (Spec (CommRingCat.of (A ⧸ I))).sheaf) (op ⊤)
          (fun j => ((pullbackObjUnitIso (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).inv ≫ (pullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).map (m j) ≫
        ((pullbackComp (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) a).app i.ker.sheaf ≪≫ (pullbackCongr sq.w.symm).app i.ker.sheaf ≪≫ ((pullbackComp k i).app i.ker.sheaf).symm ≪≫ (pullback k).mapIso i.conormalObjIsoPullbackKer.symm).hom).val.app (op ⊤) (1 : Γ(Spec (CommRingCat.of (A ⧸ I)), ⊤)))) :
    eE.inv = μ[(A ⧸ I), (Ideal.Quotient.mk I g.det)] ≫ eE₀.inv := by
  obtain ⟨β, hβ⟩ := exists_unitScalar_ringHom (A ⧸ I)
  have hmm : ∀ j, m j = ∑ l, μ[A, (g j l)] ≫ m₀ l := fun j => by
    rw [← cancel_mono ((pullback a).map i.ker.sheafι ≫ (pullbackObjUnitIso a).hom), hm, hg, unitScalar_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Category.assoc, hm₀, unitScalar_comp]
  let q := (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
  let v := ((pullbackComp (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) a).app i.ker.sheaf ≪≫ (pullbackCongr sq.w.symm).app i.ker.sheaf ≪≫ ((pullbackComp k i).app i.ker.sheaf).symm ≪≫ (pullback k).mapIso i.conormalObjIsoPullbackKer.symm)
  have hπ : ∀ j, (pullbackObjUnitIso q).inv ≫ (pullback q).map (m j) ≫ v.hom =
      ∑ l, μ[(A ⧸ I), (Ideal.Quotient.mk I (g j l))] ≫
        (pullbackObjUnitIso q).inv ≫ (pullback q).map (m₀ l) ≫ v.hom := fun j => by
    rw [hmm]
    exact pullbackMaps_sum_chase (pullback q) (pullbackObjUnitIso q) v.hom Finset.univ
      (fun l => μ[A, (g j l)]) (fun l => μ[(A ⧸ I), (Ideal.Quotient.mk I (g j l))]) m₀
      (fun l => unitScalar_pullback (Ideal.Quotient.mk I) (g j l))
  have hs : ∀ j, ((pullbackObjUnitIso q).inv ≫ (pullback q).map (m j) ≫ v.hom).val.app (op ⊤)
        (1 : Γ(Spec (CommRingCat.of (A ⧸ I)), ⊤)) =
      ∑ l, ((β.comp (Ideal.Quotient.mk I)).mapMatrix g) j l •
        ((pullbackObjUnitIso q).inv ≫ (pullback q).map (m₀ l) ≫ v.hom).val.app (op ⊤)
          (1 : Γ(Spec (CommRingCat.of (A ⧸ I)), ⊤)) := fun j => by
    rw [hπ]
    refine (unitHom_sum_one _ _).trans (Finset.sum_congr rfl fun l _ => ?_)
    refine (unitHom_comp_one _ _).trans ?_
    exact congrArg (· • _) (hβ (Ideal.Quotient.mk I (g j l))).symm
  have hw := exteriorPowerMk_sum_smul ((pullback k).obj i.conormal.obj) c _ _ _ hs
  have hcmp : IsIso ((pullbackExteriorPowerComparison k c).app i.conormal.obj) := inferInstance
  rw [← cancel_mono ((pullbackExteriorPowerComparison k c).app i.conormal.obj), Category.assoc]
  refine unitHom_ext_one _ _ (h.trans (hw.trans ?_))
  refine Eq.trans ?_ (unitHom_comp_one _ _).symm
  rw [← h₀, ← RingHom.map_det]
  exact congrArg (· • _) (hβ (Ideal.Quotient.mk I g.det))

end HodgeAtoms
