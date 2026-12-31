module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso

public section
namespace HodgeAtoms

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

universe u

/-- A two-term complex of finite locally free `O_{S_et}`-modules, in degrees `-1` and `0` and
zero elsewhere, is perfect of amplitude contained in `[-1, 0]` on the scheme `S` regarded as a
Deligne–Mumford stack: the identity chart with the complex itself as local presentation
witnesses the definition. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_nonvacuous"]
theorem perfectAmplitudeComplex_of_finiteLocallyFree {S : Scheme.{u}}
    (hS : IsDeligneMumford (schemeStack S))
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor)))]
    (F : CochainComplex (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor))) ℤ)
    (hFz : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (F.X n))
    (hFf : ∀ n : ℤ, n = -1 ∨ n = 0 →
      SheafOfModules.isFiniteLocallyFree
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor)) (F.X n)) :
    PerfectAmplitudeComplex (schemeStack S) hS
      ((DerivedCategory.Q (C := SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (schemeStack S).toSchPseudofunctor)))).obj F) := by
  have hEtale : IsRepresentableWith (HoldsViaSome @Etale)
      (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) := by
    refine IsRepresentableWith.of_fiberwiseEquiv (𝟙 (schemeStack S))
      (StackInGroupoids.Hom.isFiberwiseEquiv_id _) _ ?_
    intro T
    refine ⟨⟨T, 𝟙 (yoneda.obj T), TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _⟩, ?_⟩
    have hid : yoneda.preimage (𝟙 (yoneda.obj T) ≫ 𝟙 (yoneda.obj T)) = 𝟙 T := by
      simp
    rw [hid]
    exact inferInstanceAs (Etale (𝟙 T))
  have hIsoRep : IsRepresentableWith (fun {_ _} f => IsIso f)
      (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) := by
    refine IsRepresentableWith.of_fiberwiseEquiv (𝟙 (schemeStack S))
      (StackInGroupoids.Hom.isFiberwiseEquiv_id _) _ ?_
    intro T
    exact inferInstanceAs (IsIso (𝟙 (yoneda.obj T)))
  refine ⟨PUnit, fun _ => S,
    fun _ => Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor, ?_, ?_, ?_⟩
  · intro i
    exact hEtale
  · intro T t x
    obtain ⟨R, hR⟩ := hIsoRep.2.2 T t
    have : IsIso R.toBase := hR
    refine ⟨PUnit.unit, R, Points.map (inv R.toBase) (schemePoint T x), ?_⟩
    calc Points.map R.toBase (Points.map (inv R.toBase) (schemePoint T x))
        = Points.map (inv R.toBase ≫ R.toBase) (schemePoint T x) :=
          (pointsMap_comp _ _ _).symm
      _ = Points.map (𝟙 _) (schemePoint T x) := by rw [IsIso.inv_hom_id]
      _ = schemePoint T x := pointsMap_id _ _
  · intro i
    refine ⟨hS, inferInstance, F, hFz, hFf, ⟨?_⟩⟩
    exact (HodgeAtoms.Stack.dmDerivedPullbackIdentityIso (schemeStack S) hS).app _

end HodgeAtoms
