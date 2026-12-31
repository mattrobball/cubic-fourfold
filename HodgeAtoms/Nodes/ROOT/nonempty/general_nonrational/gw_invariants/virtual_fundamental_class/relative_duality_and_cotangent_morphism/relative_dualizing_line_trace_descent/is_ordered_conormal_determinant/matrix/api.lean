module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_ordered_conormal_determinant
import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulSequenceIdeal_eq_functionalRange
import StacksFrontier.AlgebraicGeometry.Modules.TildeExactness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_scheme_affine_koszul_trace.unitScalar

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

/-- A composite with an isomorphism on each side of a monomorphism is a monomorphism. -/
theorem mono_frame_chase {𝒞 : Type*} [Category 𝒞] {K T U V : 𝒞} (e : K ≅ T) (s : T ⟶ U) (u : U ≅ V)
    (w : K ⟶ V) (h : e.hom ≫ s ≫ u.hom = w) (hs : Mono s) : Mono w := by
  subst h
  infer_instance

/-- The map from the structure sheaf to the ideal given by an element, followed by the inclusion of the
ideal, is multiplication by the element. -/
theorem toSpan_frame_chase {𝒜 𝒞 : Type*} [Category 𝒜] [Category 𝒞] (F : 𝒜 ⥤ 𝒞) {S I' : 𝒜} {K V : 𝒞}
    (e : K ≅ F.obj I') (s : I' ⟶ S) (u : F.obj S ≅ V) (w : K ⟶ V) (p : S ⟶ I') {y : S ⟶ S}
    (h : e.hom ≫ F.map s ≫ u.hom = w) (hp : p ≫ s = y) :
    (u.inv ≫ F.map p ≫ e.inv) ≫ w = u.inv ≫ F.map y ≫ u.hom := by
  subst h hp
  simp

/-- The ordered frame of the conormal determinant in terms of the maps from the structure sheaf to the
ideal sheaf given by the regular sequence, over any name of the ideal. -/
theorem IsOrderedConormalDeterminant.exists_maps
    {C P : Scheme.{u}} (i : C ⟶ P) [IsClosedImmersion i]
    {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A)
    (a : Spec (CommRingCat.of A) ⟶ P) (I : Ideal A) (h : (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) = I)
    (k₀ : Spec (CommRingCat.of (A ⧸ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) ⟶ C) (k : Spec (CommRingCat.of (A ⧸ I)) ⟶ C) (hk : HEq k₀ k)
    (sq₀ : IsPullback k₀ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) i a)
    (sq : IsPullback k (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) i a)
    (eI : (pullback a).obj i.ker.sheaf ≅ tilde (ModuleCat.of A (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))
    (eE₀ : (pullback k₀).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _)
    (eE : (pullback k).obj ((SheafOfModules.exteriorPower C.sheaf c).obj i.conormal.obj) ≅ 𝟙_ _) (hE : HEq eE₀ eE)
    (H : IsOrderedConormalDeterminant i r a k₀ sq₀ eI eE₀) :
    Mono ((pullback a).map i.ker.sheafι ≫ (pullbackObjUnitIso a).hom) ∧
    ∃ m : Fin c → (𝟙_ (Spec (CommRingCat.of A)).Modules ⟶ (pullback a).obj i.ker.sheaf),
      (∀ j, m j ≫ ((pullback a).map i.ker.sheafι ≫ (pullbackObjUnitIso a).hom) = μ[A, (r j)]) ∧
      (eE.inv ≫ (pullbackExteriorPowerComparison k c).app i.conormal.obj).val.app (op ⊤)
          (1 : Γ(Spec (CommRingCat.of (A ⧸ I)), ⊤)) =
        SheafOfModules.exteriorPowerMk ((pullback k).obj i.conormal.obj)
          (R := (Spec (CommRingCat.of (A ⧸ I))).sheaf) (op ⊤)
          (fun j => ((pullbackObjUnitIso (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).inv ≫ (pullback (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).map (m j) ≫
        ((pullbackComp (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) a).app i.ker.sheaf ≪≫ (pullbackCongr sq.w.symm).app i.ker.sheaf ≪≫ ((pullbackComp k i).app i.ker.sheaf).symm ≪≫ (pullback k).mapIso i.conormalObjIsoPullbackKer.symm).hom).val.app (op ⊤) (1 : Γ(Spec (CommRingCat.of (A ⧸ I)), ⊤))) := by
  subst h
  obtain rfl := eq_of_heq hk
  obtain rfl := eq_of_heq hE
  obtain ⟨h1, h2⟩ := H
  let F := tilde.functor (CommRingCat.of A)
  have hF : F.Additive := ⟨fun {X Y} f g => tilde.map_add f g⟩
  have hlim : Limits.PreservesFiniteLimits F := Stacks.AlgebraicGeometry.tilde.preservesFiniteLimits _
  have hr : ∀ j, r j ∈ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) := fun j => by
    rw [koszulSequenceIdeal_eq_functionalRange]
    exact Ideal.subset_span (by simp [List.mem_ofFn])
  refine ⟨?_, fun j => (tildeSelf (R := CommRingCat.of A)).inv ≫ F.map (ModuleCat.ofHom
    (LinearMap.toSpanSingleton A (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))) ⟨r j, hr j⟩)) ≫ eI.inv, fun j => ?_, ?_⟩
  · have hm : Mono (ModuleCat.ofHom (Submodule.subtype (Ideal.span (Set.range (dotProductEquiv A (Fin c) r))))) :=
      (ModuleCat.mono_iff_injective _).2 Subtype.val_injective
    have hm' : Mono (F.map (ModuleCat.ofHom (Submodule.subtype (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))) := inferInstance
    exact mono_frame_chase _ _ _ _ h1 hm'
  · refine toSpan_frame_chase F _ _ _ _ _ h1 ?_
    ext
    simp
  · exact h2.trans (SheafOfModules.exteriorPowerMk_def (R := (Spec (CommRingCat.of
      (A ⧸ (Ideal.span (Set.range (dotProductEquiv A (Fin c) r)))))).sheaf) _ (op ⊤) _).symm

end HodgeAtoms
