module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import StacksFrontier.AlgebraicGeometry.Flatness.Flattening.StalkIsoSpreadout
import StacksFrontier.AlgebraicGeometry.ModuleLimits.ReflectIso
import StacksFrontier.AlgebraicGeometry.Descent.QuasiCoherent.FlatFamilyReflection
import StacksFrontier.AlgebraicGeometry.Morphism.TwistEventual

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry (FiniteLocallyFreeSheaf)

namespace HodgeAtoms.HilbertGraph

universe u

/-- A morphism of finite locally free sheaves which is an isomorphism on the fibre at a point is
an isomorphism over an open neighbourhood of that point. No coherence is assumed. -/
theorem exists_opens_isIso_pullback_of_residueField {S : Scheme.{u}}
    (F G : FiniteLocallyFreeSheaf S) (φ : F.obj ⟶ G.obj) (x : S)
    (h : IsIso ((Scheme.Modules.pullback (S.fromSpecResidueField x)).map φ)) :
    ∃ W : S.Opens, x ∈ W ∧ IsIso ((Scheme.Modules.pullback W.ι).map φ) := by
  have hF : F.obj.IsFinitePresentation := F.property.2
  have hG : G.obj.IsFinitePresentation := G.property.2
  have hFt : F.obj.IsFiniteType := inferInstance
  have hGt : G.obj.IsFiniteType := inferInstance
  have hst := Stacks.AlgebraicGeometry.isIso_stalk_of_isIso_residuePullback φ x
    (FiniteLocallyFreeSheaf.free_stalk F x) (FiniteLocallyFreeSheaf.finite_stalk F x)
    (FiniteLocallyFreeSheaf.free_stalk G x) (FiniteLocallyFreeSheaf.finite_stalk G x) h
  exact Stacks.AlgebraicGeometry.exists_isIso_pullback_open_of_stalk_isIso_on_open φ ⊤
    (Scheme.Modules.isFinitePresentation_pullback (⊤ : S.Opens).ι G.obj) x trivial hst

/-- Isomorphy of a morphism of modules over the spectrum of a field descends along a field
extension. -/
theorem isIso_of_isIso_pullback_specMap_field {k K : CommRingCat.{u}} (hk : IsField k)
    [Nontrivial K] (f : k ⟶ K) {M N : (Spec k).Modules} (φ : M ⟶ N)
    (h : IsIso ((Scheme.Modules.pullback (Spec.map f)).map φ)) : IsIso φ := by
  let _ := hk.toField
  have hflat : Flat (Spec.map f) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := f.hom.toAlgebra
    exact (inferInstance : Module.Flat k K)
  have hsub : Subsingleton (Spec k) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have hne : Nonempty (Spec K) := inferInstanceAs (Nonempty (PrimeSpectrum K))
  exact Stacks.Descent.isIso_of_forall_isIso_pullback (fun _ : Unit => Spec.map f)
    (fun s => ⟨(), Classical.arbitrary _, Subsingleton.elim _ _⟩) φ (fun _ => h)

/-- The isomorphism locus of a morphism of finite locally free sheaves: an open through which a
morphism `T ⟶ S` factors exactly when the pullback of the morphism to `T` is an isomorphism. -/
theorem exists_opens_isIso_pullback_iff {S : Scheme.{u}} (F G : FiniteLocallyFreeSheaf S)
    (φ : F.obj ⟶ G.obj) :
    ∃ U : S.Opens, ∀ {T : Scheme.{u}} (a : T ⟶ S),
      (∃ b : T ⟶ U.toScheme, b ≫ U.ι = a) ↔ IsIso ((Scheme.Modules.pullback a).map φ) := by
  have hopen : IsOpen {x : S | ∃ W : S.Opens, x ∈ W ∧
      IsIso ((Scheme.Modules.pullback W.ι).map φ)} :=
    isOpen_iff_forall_mem_open.mpr fun x ⟨W, hx, hW⟩ => ⟨W, fun _ hy => ⟨W, hy, hW⟩, W.isOpen, hx⟩
  refine ⟨⟨_, hopen⟩, fun {T} a => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨b, hb⟩
    refine Stacks.AlgebraicGeometry.Tag07ZGTwist.isIso_of_isIso_pullback_locally _ fun t => ?_
    obtain ⟨W, htW, hW⟩ : ∃ W : S.Opens, a t ∈ W ∧
        IsIso ((Scheme.Modules.pullback W.ι).map φ) := by
      rw [← hb]
      exact (b t).2
    refine ⟨(a ⁻¹ᵁ W).toScheme, (a ⁻¹ᵁ W).ι, inferInstance, ?_, ?_⟩
    · rw [Scheme.Opens.range_ι]
      exact htW
    · refine (Stacks.AlgebraicGeometry.ModuleLimits.isIso_pullback_map_comp_iff
        (a ⁻¹ᵁ W).ι a _ rfl φ).mpr ?_
      refine Stacks.AlgebraicGeometry.isIso_pullback_map_of_range_le φ W hW _ ?_
      rintro _ ⟨y, rfl⟩
      exact y.2
  · have hrange : Set.range a ⊆ Set.range (Scheme.Opens.ι ⟨_, hopen⟩) := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨t, rfl⟩
      refine exists_opens_isIso_pullback_of_residueField F G φ (a t) ?_
      refine isIso_of_isIso_pullback_specMap_field (Field.toIsField _) (a.residueFieldMap t) _ ?_
      refine (Stacks.AlgebraicGeometry.ModuleLimits.isIso_pullback_map_comp_iff _ _ _
        (a.SpecMap_residueFieldMap_fromSpecResidueField t) φ).mpr ?_
      exact (Stacks.AlgebraicGeometry.ModuleLimits.isIso_pullback_map_comp_iff _ _ _ rfl φ).mp
        (Functor.map_isIso (Scheme.Modules.pullback (T.fromSpecResidueField t)) _)
    exact ⟨IsOpenImmersion.lift _ a hrange, IsOpenImmersion.lift_fac _ a hrange⟩

end HodgeAtoms.HilbertGraph
