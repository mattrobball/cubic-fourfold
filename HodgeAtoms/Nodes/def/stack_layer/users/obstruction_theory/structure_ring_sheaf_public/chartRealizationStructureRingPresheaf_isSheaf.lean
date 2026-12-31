module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.underlying_presheaf_overlap_pullback
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_scheme_family_local_lifting
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.structure_ring_sheaf
import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

/-!
# The structure ring presheaf on the scheme-chart étale site is a sheaf

New-layer restatement (over all schemes of a universe `u`, no base) of the old node
`…quasi_coherent_pullback.structure_ring_sheaf` (stated there for algebraic spaces over `Spec ℂ`
at universe 0; nothing in it uses the complex numbers). An algebraic space is TauCeti's
`AlgSpace`, regarded as a stack through `ofAlgSpace`.
-/

@[expose] public section

open CategoryTheory TauCeti.AlgebraicGeometry.Spaces
open Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u


/-- For an algebraic space `X`, its structure-ring presheaf on the étale site of scheme objects
(with stored charts) satisfies descent: it is a sheaf of rings for the étale topology. -/
@[blueprint "def.stack_layer.users.obstruction_theory.structure_ring_sheaf"]
theorem chartRealizationStructureRingPresheaf_isSheaf (X : AlgSpace.{u}) :
    Presheaf.IsSheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
      (chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor ⋙
        forget₂ CommRingCat RingCat) := by
  apply (Presheaf.isSheaf_iff_isSheaf_forget
    (J := schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
    (P' := chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor ⋙
        forget₂ CommRingCat RingCat)
    (s := forget RingCat)).2
  rw [CategoryTheory.isSheaf_iff_isSheaf_of_type]
  rw [schemeObjectSite, Precoverage.isSheaf_toGrothendieck_iff]
  generalize (ofAlgSpace X).toSchPseudofunctor = S
  intro A B f R hR
  rw [Precoverage.mem_comap_iff] at hR
  intro x hx
  let I := InducedCategory (AlgebraicSpaceEtaleObject S)
    (fun A : SchemeChartEtaleObjectData S => A.object)
  let ob : I → AlgebraicSpaceEtaleObject S := fun A => SchemeChartEtaleObjectData.object A
  let mkC : ∀ (P : AlgebraicSpaceEtaleObject S) (U : Scheme.{u}), (P.V.obj ≅ yoneda.obj U) → I :=
    fun P U e => (⟨P, U, ObjectProperty.isoMk _ e⟩ : SchemeChartEtaleObjectData S)
  let ι := Σ C : I, {h : C ⟶ B // (Sieve.pullback f (Sieve.generate R)).arrows h}
  have hcov : ∀ (T : Scheme.{u}) (b : (ob B).V.obj.obj (op T)),
      (⨆ p : ι, Presheaf.imageSieve (EtaleSiteHom.φ p.2.1.hom).hom b) ∈
        Scheme.fppfTopology T := by
    intro T b
    obtain ⟨Q, g, hQ, hg, hmem, hsurj⟩ := etaleSite_pullback_refineBySchemes S
      ((inducedFunctor (fun A : SchemeChartEtaleObjectData S => A.object)).map f) _ hR
    have hcover := etaleSchemeFamily_localLifting (fun i => (Q i).V)
      (fun i => EtaleSiteHom.φ (g i)) hQ hg hsurj T b
    refine Scheme.fppfTopology.superset_covering (iSup_le fun i => ?_) hcover
    have := hQ i
    obtain ⟨Y, h', r, hr, e⟩ := hmem i
    cases hr with
    | of hu =>
      let C : I := mkC (Q i) (Q i).V.obj.reprX (Q i).V.obj.reprW.symm
      let p : ι := ⟨C, InducedCategory.homMk (g i),
        ⟨_, InducedCategory.homMk h', _, hu, InducedCategory.hom_ext e⟩⟩
      exact le_iSup (fun p : ι => Presheaf.imageSieve (EtaleSiteHom.φ p.2.1.hom).hom b) p
  have hcompat : ∀ (p q : ι) (T : Scheme.{u}) (y₁ : (ob p.1).V.obj.obj (op T))
      (y₂ : (ob q.1).V.obj.obj (op T)),
      (EtaleSiteHom.φ p.2.1.hom).hom.app (op T) y₁ =
        (EtaleSiteHom.φ q.2.1.hom).hom.app (op T) y₂ →
      (((x p.2.1 p.2.2 : globalFunctions (ob p.1).V.obj)).1
          (Functor.elementsMk _ (op T) y₁) : Γ(T, ⊤)) =
        (x q.2.1 q.2.2 : globalFunctions (ob q.1).V.obj).1
          (Functor.elementsMk _ (op T) y₂) := by
    rintro ⟨C₁, h₁, hh₁⟩ ⟨C₂, h₂, hh₂⟩ T y₁ y₂ e
    obtain ⟨P, p₁, p₂, hc, -, hpb⟩ := underlyingPresheafOverlapPullback S (ob C₁) (ob C₂) (ob B)
      h₁.hom h₂.hom
    let chartIso : ∀ C : I, (ob C).V.obj ≅ yoneda.obj (SchemeChartEtaleObjectData.U C) :=
      fun C => (ObjectProperty.ι _).mapIso (SchemeChartEtaleObjectData.chart C)
    let e₁ := chartIso C₁
    let e₂ := chartIso C₂
    let eB := chartIso B
    let a := yoneda.preimage (e₁.inv ≫ (EtaleSiteHom.φ h₁.hom).hom ≫ eB.hom)
    let b := yoneda.preimage (e₂.inv ≫ (EtaleSiteHom.φ h₂.hom).hom ≫ eB.hom)
    have hY := (IsPullback.of_hasPullback a b).map yoneda
    have hpb' : IsPullback ((EtaleSiteHom.φ p₁).hom ≫ e₁.hom) ((EtaleSiteHom.φ p₂).hom ≫ e₂.hom)
        (yoneda.map a) (yoneda.map b) :=
      IsPullback.of_iso hpb (Iso.refl _) e₁ e₂ eB (by simp) (by simp) (by simp [a]) (by simp [b])
    let eP : P.V.obj ≅ yoneda.obj (Limits.pullback a b) := hpb'.isoIsPullback _ _ hY
    have hT := hpb.map ((evaluation _ _).obj (op T))
    obtain ⟨z, rfl, rfl⟩ := Limits.Types.exists_of_isPullback hT y₁ y₂ e
    let C : I := mkC P _ eP
    have hxc := hx (Y₁ := C₁) (Y₂ := C₂) (Z := C) (InducedCategory.homMk p₁)
      (InducedCategory.homMk p₂) hh₁ hh₂ (InducedCategory.hom_ext hc)
    have hres := congrArg
      (fun s : globalFunctions P.V.obj => (s.1 (Functor.elementsMk _ (op T) z) : Γ(T, ⊤))) hxc
    exact (globalFunctionsMap_apply_val p₁.φ.hom (x h₁ hh₁) (Functor.elementsMk _ (op T) z)).symm.trans
      (hres.trans (globalFunctionsMap_apply_val p₂.φ.hom (x h₂ hh₂) (Functor.elementsMk _ (op T) z)))
  obtain ⟨t, ht, huniq⟩ := globalFunctions_existsUnique_of_localLift (ι := ι)
    (B := (ob B).V.obj) (fun p => (ob p.1).V.obj) (fun p => (EtaleSiteHom.φ p.2.1.hom).hom) hcov
    (fun p => x p.2.1 p.2.2) hcompat
  exact ⟨t, fun C h hh => ht ⟨C, h, hh⟩, fun t' ht' => huniq t' fun p => ht' p.2.1 p.2.2⟩

end HodgeAtoms.Stack
