module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf3.fixed_component_character_weight
import Hironaka.Scheme.ProjectiveBundle.Defs
import StacksFrontier.AlgebraicGeometry.Constructions.ProjPointOfRingHom
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import Hironaka.Algebra.SymmetricAlgebra.Away
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.character_weight_coproduct_is_iso.weight_proj_sum
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CoherentAdicSystem.AffineComparison
import StacksFrontier.AlgebraicGeometry.Cohomology.UniformVanishing.CoverNumber
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.SplitSections
import StacksFrontier.AlgebraicGeometry.Modules.RestrictLocality
import StacksFrontier.AlgebraicGeometry.Divisors.AssociatedPoints.Finiteness
import StacksFrontier.AlgebraicGeometry.LocalCohomology.CanonicalSectionsInjective
import StacksFrontier.AlgebraicGeometry.ModuleLimits.RestrictGlue
import StacksFrontier.AlgebraicGeometry.FormalGeometry.AlgebraizeAffine
import Oka.AlgebraicGeometry.Modules.CocycleTwist
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.TensorComparisonReading

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CartesianMonoidalCategory Opposite
open scoped MonObj TensorProduct

namespace HodgeAtoms

local notation "S[" R "]" => Spec (CommRingCat.of R)
local notation "G[" R "]" => Grp.X (TauCeti.SplitTorus.groupScheme R (Fin 1))
local notation "H[" R "]" => MonoidAlgebra R (TauCeti.SplitTorus.characterGroup (Fin 1))
local notation "χ" b => Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) b)

/-- Finite affine weight support: over an affine open `U` whose sections of `E`
are a finite module, only finitely many weight projections of sections of `E`
over `U` are nonzero. Each generator has finite weight support in the comodule
`D.on_affines` assigns to `U`, and the sheaf projection is linear, so the union
of the generator supports works for every section. -/
theorem leaf4_affine_weight_support
    {R : Type} [CommRing R] {X : Scheme} (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)]
    (E : X.Modules)
    (L : @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance X p inferInstance E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq)
    (U : X.Opens) (hU : IsAffineOpen U)
    (hfin : Module.Finite Γ(X, U) Γ(E, U)) :
    ∃ s : Finset ℤ, ∀ b ∉ s, ∀ m : Γ(E, U),
      Scheme.Modules.Hom.app (D.projection b) U m = 0 := by
  classical
  letI : X.Over (S[R]) := ⟨p⟩
  letI : Module Γ(X, U) (E.val.obj (op U)) := (E.val.obj (op U)).isModule
  letI : Module R (E.val.obj (op U)) :=
    Module.compHom _ ((X.baseRingToStructurePresheaf R).app (op U)).hom
  obtain ⟨ρ, _, _, _, _, hproj⟩ := D.on_affines
  let Ua : {V : X.Opens // IsAffineOpen V} := ⟨U, hU⟩
  letI : TauCeti.Comodule R (H[R]) (E.val.obj (op U)) := ρ Ua
  obtain ⟨n, gens, hgens⟩ := Module.Finite.exists_fin (R := Γ(X, U)) (M := Γ(E, U))
  have hgen_supp : ∀ i : Fin n, ∃ t : Finset ℤ,
      ∀ b ∉ t,
        TauCeti.Comodule.weightProj R (TauCeti.SplitTorus.characterGroup (Fin 1))
          (E.val.obj (op U)) (χ b) (gens i) = 0 := by
    intro i
    obtain ⟨t, ht0, _⟩ :=
      comodule_eq_sum_weightProj_rankOne (R := R) (V := E.val.obj (op U)) (gens i)
    exact ⟨t, ht0⟩
  choose t ht using hgen_supp
  refine ⟨Finset.univ.biUnion t, fun b hb m => ?_⟩
  have hwt_gens : ∀ i : Fin n,
      TauCeti.Comodule.weightProj R (TauCeti.SplitTorus.characterGroup (Fin 1))
        (E.val.obj (op U)) (χ b) (gens i) = 0 := by
    intro i
    exact ht i b (fun hin => hb (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hin⟩))
  let πapp := ConcreteCategory.hom (Scheme.Modules.Hom.app (D.projection b) U)
  have hleft (x : Γ((D.summand b).toSheafOfModules, U)) :
      πapp (Scheme.Modules.Hom.app (D.summand b).ι U x) = x := by
    have hφ :
        Scheme.Modules.Hom.app ((D.summand b).ι ≫ D.projection b) U =
          Scheme.Modules.Hom.app (𝟙 ((D.summand b).toSheafOfModules)) U :=
      congrArg (fun φ => Scheme.Modules.Hom.app φ U) (D.inclusion_projection b)
    have hφ' :
        Scheme.Modules.Hom.app (D.summand b).ι U ≫
            Scheme.Modules.Hom.app (D.projection b) U =
          𝟙 _ :=
      calc
        Scheme.Modules.Hom.app (D.summand b).ι U ≫
            Scheme.Modules.Hom.app (D.projection b) U =
          Scheme.Modules.Hom.app ((D.summand b).ι ≫ D.projection b) U :=
          (Scheme.Modules.Hom.comp_app (D.summand b).ι (D.projection b)).symm
        _ = Scheme.Modules.Hom.app (𝟙 ((D.summand b).toSheafOfModules)) U := hφ
        _ = 𝟙 _ := Scheme.Modules.Hom.id_app _
    have hx := congrArg (fun f => (ConcreteCategory.hom f) x) hφ'
    rw [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hx
    exact hx
  have hadd (x y : Γ(E, U)) : πapp (x + y) = πapp x + πapp y := map_add πapp x y
  have hzero : πapp 0 = 0 := map_zero πapp
  have hπ_gens : ∀ i : Fin n, πapp (gens i) = 0 := by
    intro i
    have hιπ := hproj b Ua (gens i)
    rw [hwt_gens i] at hιπ
    have h := congrArg πapp hιπ
    -- h : πapp (ι.app (π.app gens)) = πapp 0
    exact (hleft _).symm.trans (h.trans hzero)
  have hm : m ∈ Submodule.span (Γ(X, U)) (Set.range gens) := by
    rw [hgens]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun (R := Γ(X, U)) (M := Γ(E, U)) (v := gens)).1 hm
  -- Goal is Hom.app π m = 0, i.e. πapp m = 0
  change πapp m = 0
  rw [← hc]
  have hmap_sum (s : Finset (Fin n)) :
      πapp (∑ i ∈ s, c i • gens i) = ∑ i ∈ s, πapp (c i • gens i) := by
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | insert i s his ih =>
      simp only [Finset.sum_insert his, hadd, ih]
  rw [hmap_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  letI : Module Γ(X, U) Γ((D.summand b).toSheafOfModules, U) :=
    (((D.summand b).toSheafOfModules).val.obj (op U)).isModule
  -- Hom.app_smul: π.app (r • x) = r • π.app x
  have hsmul := Scheme.Modules.Hom.app_smul (D.projection b) (c i) (gens i)
  have hsmul' : πapp (c i • gens i) = c i • (πapp (gens i)) := by
    simpa [πapp] using hsmul
  rw [hsmul', hπ_gens i, smul_zero]

/-- Restriction to an affine open of a morphism of quasi-coherent sheaves that
kills every section over that open is zero: on the affine scheme the morphism
is determined by its map on global sections. -/
theorem leaf4_restrict_eq_zero_of_app_affine_eq_zero
    {X : Scheme} {E F : X.Modules} [E.IsQuasicoherent] [F.IsQuasicoherent]
    (φ : E ⟶ F) (U : X.Opens) (hU : IsAffineOpen U)
    (h : ∀ m : Γ(E, U), Scheme.Modules.Hom.app φ U m = 0) :
    (Scheme.Modules.restrictFunctor U.ι).map φ = 0 := by
  haveI : IsAffine U.toScheme := hU
  apply Stacks.Coherent.affineQuasicoherentHom_ext
  ext m
  change Scheme.Modules.Hom.app ((Scheme.Modules.restrictFunctor U.ι).map φ) ⊤ m = 0
  -- Transport the section to `Γ(E, U)` along the restriction iso and `ι_image_top`.
  set x : Γ(E, U.ι ''ᵁ ⊤) := (E.restrictAppIso U.ι ⊤).hom m with hx_def
  have hx : Scheme.Modules.Hom.app φ (U.ι ''ᵁ ⊤) x = 0 := by
    have h0 := h (E.val.map (eqToHom (Scheme.Opens.ι_image_top U).symm).op x)
    have hnat : Scheme.Modules.Hom.app φ U
        (E.val.map (eqToHom (Scheme.Opens.ι_image_top U).symm).op x) =
        F.val.map (eqToHom (Scheme.Opens.ι_image_top U).symm).op
          (Scheme.Modules.Hom.app φ (U.ι ''ᵁ ⊤) x) :=
      ConcreteCategory.congr_hom
        (φ.val.naturality (eqToHom (Scheme.Opens.ι_image_top U).symm).op) x
    rw [hnat] at h0
    have hcancel := Stacks.AlgebraicGeometry.TopDegreeBaseChange.presheaf_map_ι_image_top_cancel' (M := F) U (Scheme.Modules.Hom.app φ (U.ι ''ᵁ ⊤) x)
    exact hcancel.symm.trans
      ((congrArg (F.val.map (eqToHom (Scheme.Opens.ι_image_top U)).op) h0).trans
        (map_zero _))
  have key := Stacks.AlgebraicGeometry.ModuleLimits.restrictFunctor_map_app_apply φ
    (⊤ : U.toScheme.Opens) x
  rw [hx] at key
  have key2 := congrArg (fun y => (F.restrictAppIso U.ι ⊤).inv y) key
  simp only [hx_def, Iso.hom_inv_id_apply, map_zero] at key2
  exact key2

/-- Finite global weight support: for a trivial torus action on a quasi-compact
scheme and a coherent linearized sheaf, the composite of the weight-`b`
projection with its inclusion is zero for all but finitely many `b`. Finitely
many affine opens cover the scheme; on each one the sections of a coherent
sheaf are a finite module, so the affine support step applies, and vanishing
on the cover gives vanishing of the composite. -/
theorem leaf4_global_weight_support
    {R : Type} [CommRing R] {X : Scheme} (p : X ⟶ S[R]) [ModObj (G[R]) (Over.mk p)]
    [QuasiCompact p]
    (E : X.Modules)
    (L : @CoherentLinearizationGeneral (S[R]) (G[R]) inferInstance X p inferInstance E)
    (haq : (Over.forget (S[R])).map (ModObj.smul (M := G[R]) (X := Over.mk p)) =
      (Over.forget (S[R])).map (snd (G[R]) (Over.mk p)))
    (D : CharacterWeightDecomposition p E L haq) :
    ∃ s : Finset ℤ, ∀ b ∉ s, D.projection b ≫ (D.summand b).ι = 0 := by
  classical
  letI : SheafOfModules.IsCoherent E := L.isCoherent
  letI : E.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent E
  letI : E.IsFiniteType := SheafOfModules.IsCoherent.isFiniteType E
  have hcomp : IsCompact ((⊤ : X.Opens) : Set X) := by
    have hpre := QuasiCompact.isCompact_preimage (f := p) Set.univ isOpen_univ
      isCompact_univ
    simpa using hpre
  obtain ⟨n, U, hUaff, hcover⟩ := Stacks.AlgebraicGeometry.exists_finite_affineOpen_cover (⊤ : X.Opens) hcomp
  have hfin : ∀ i, Module.Finite Γ(X, U i) Γ(E, U i) := by
    intro i
    haveI : (E.restrict (hUaff i).fromSpec).IsQuasicoherent :=
      Scheme.Modules.isQuasicoherent_restrictFunctor _ E
    haveI : (E.restrict (hUaff i).fromSpec).IsFiniteType :=
      Stacks.AlgebraicGeometry.isFiniteType_restrict _ E
    have hfinTop : Module.Finite Γ(X, U i) Γ(E.restrict (hUaff i).fromSpec, ⊤) :=
      Stacks.AlgebraicGeometry.moduleFinite_of_isFiniteType_qc _ _
    exact Module.Finite.equiv (Stacks.AlgebraicGeometry.affineSectionsLinearEquiv E (hUaff i))
  have hsupp : ∀ i, ∃ s : Finset ℤ, ∀ b ∉ s, ∀ m : Γ(E, U i),
      Scheme.Modules.Hom.app (D.projection b) (U i) m = 0 := fun i =>
    leaf4_affine_weight_support p E L haq D (U i) (hUaff i) (hfin i)
  choose s hs using hsupp
  refine ⟨Finset.univ.biUnion s, fun b hb => ?_⟩
  apply Stacks.LocalCohomology.hom_eq_zero_of_restrict_cover _ U hcover
  intro i
  apply leaf4_restrict_eq_zero_of_app_affine_eq_zero _ (U i) (hUaff i)
  intro m
  have hπ : Scheme.Modules.Hom.app (D.projection b) (U i) m = 0 :=
    hs i b (fun hin => hb (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hin⟩)) m
  have happ : Scheme.Modules.Hom.app (D.projection b ≫ (D.summand b).ι) (U i) m =
      Scheme.Modules.Hom.app (D.summand b).ι (U i)
        (Scheme.Modules.Hom.app (D.projection b) (U i) m) :=
    ConcreteCategory.congr_hom (Scheme.Modules.Hom.comp_app _ _) m
  rw [happ, hπ]
  exact map_zero _

end HodgeAtoms
