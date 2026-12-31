module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Mul
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Data.Fintype.Order
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.ShortExact
import TauCeti.AlgebraicGeometry.Modules.Tensor.AffineSections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.OpensBasis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_ranks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.exterior_power_mul_wedge_sections

public section

open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory
open scoped TensorProduct

namespace HodgeAtoms
universe u

/-- Wedging the first `r'` basis vectors of a basis of `M`, indexed by `Fin (r' + r'')`, with
an arbitrary element of the `r''`-th exterior power of `M` gives the top wedge of the basis
scaled by the determinant coordinate, in the quotient basis, of the image of that element
under the exterior power of a linear map killing the first block and sending the second
block to the quotient basis. -/
private theorem wedgeFirstBlockEqSmulTop {R : Type*} [CommRing R]
    {M M'' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M''] [Module R M'']
    {r' r'' : ℕ} (e : Module.Basis (Fin (r' + r'')) R M)
    (e'' : Module.Basis (Fin r'') R M'') (g : M →ₗ[R] M'')
    (hgL : ∀ k : Fin r', g (e (Fin.castAdd r'' k)) = 0)
    (hgR : ∀ t : Fin r'', g (e (Fin.natAdd r' t)) = e'' t)
    (b : ⋀[R]^r'' M) :
    exteriorPower.wedge R M r' r''
        (exteriorPower.ιMulti R r' (fun k => e (Fin.castAdd r'' k))) b
      = (e''.exteriorPowerTopEquiv (exteriorPower.map r'' g b)) •
        (exteriorPower.ιMulti R (r' + r'') fun j => e j) := by
  classical
  set firstVec : Fin r' → M := fun k => e (Fin.castAdd r'' k) with hfirst
  have hgv : ∀ (v : Fin r'' → M) (j : Fin r'') (t : Fin r''),
      e''.repr (g (v j)) t = e.repr (v j) (Fin.natAdd r' t) := by
    intro v j t
    have h1 : g (v j) = ∑ s : Fin r'', e.repr (v j) (Fin.natAdd r' s) • e'' s := by
      conv_lhs => rw [← e.sum_repr (v j)]
      rw [map_sum]
      simp only [map_smul]
      rw [← Equiv.sum_comp finSumFinEquiv
        (fun i => e.repr (v j) i • g (e i)), Fintype.sum_sum_type]
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, hgL, hgR,
        smul_zero, Finset.sum_const_zero, zero_add]
    rw [h1]
    rw [map_sum]
    simp [Finsupp.single_apply]
  have hdet : ∀ v : Fin r'' → M,
      e.det (Fin.append firstVec v) = e''.det (g ∘ v) := by
    intro v
    let AL : Matrix (Fin r') (Fin r'') R := fun l j => e.repr (v j) (Fin.castAdd r'' l)
    let AR : Matrix (Fin r'') (Fin r'') R := fun t j => e.repr (v j) (Fin.natAdd r' t)
    have hC : (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm)
          (e.toMatrix (Fin.append firstVec v))
        = Matrix.fromBlocks (1 : Matrix (Fin r') (Fin r') R) AL 0 AR := by
      ext x y
      cases x with
      | inl l =>
        cases y with
        | inl k =>
          rw [Matrix.fromBlocks_apply₁₁]
          by_cases h : l = k
          · subst h
            simp [Matrix.reindex_apply, Module.Basis.toMatrix_apply, hfirst]
          · have hne : Fin.castAdd r'' l ≠ Fin.castAdd r'' k := by
              intro he
              exact h (Fin.ext (congrArg (fun x : Fin (r' + r'') => x.val) he))
            simp [Matrix.reindex_apply, Module.Basis.toMatrix_apply, hfirst, h, hne]
        | inr t =>
          rw [Matrix.fromBlocks_apply₁₂]
          simp [Matrix.reindex_apply, Module.Basis.toMatrix_apply, hfirst, AL,
            Fin.append_right]
      | inr s =>
        cases y with
        | inl k =>
          rw [Matrix.fromBlocks_apply₂₁]
          have hne : Fin.natAdd r' s ≠ Fin.castAdd r'' k := by
            simp only [ne_eq, Fin.ext_iff, Fin.val_natAdd, Fin.val_castAdd]
            have hk := k.is_lt
            omega
          simp [Matrix.reindex_apply, Module.Basis.toMatrix_apply, hfirst,
            Fin.append_left, hne]
        | inr t =>
          rw [Matrix.fromBlocks_apply₂₂]
          simp [Matrix.reindex_apply, Module.Basis.toMatrix_apply, hfirst, AR,
            Fin.append_right]
    have hD : e''.toMatrix (g ∘ v) = AR := by
      ext t j
      simp [Module.Basis.toMatrix_apply, AR, hgv v j t]
    calc e.det (Fin.append firstVec v)
        = ((Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm)
            (e.toMatrix (Fin.append firstVec v))).det :=
          (Matrix.det_reindex_self finSumFinEquiv.symm _).symm
      _ = AR.det := by
          rw [hC, Matrix.det_fromBlocks_zero₂₁]
          simp
      _ = e''.det (g ∘ v) := by rw [Module.Basis.det_apply, hD]
  have htuple : ∀ v : Fin r'' → M,
      exteriorPower.wedge R M r' r''
          (exteriorPower.ιMulti R r' firstVec) (exteriorPower.ιMulti R r'' v)
        = (e''.det (g ∘ v)) • (exteriorPower.ιMulti R (r' + r'') fun j => e j) := by
    intro v
    rw [exteriorPower.wedge_ιMulti, e.exteriorPower_ιMulti_eq_det_smul, hdet v]
  have hext : exteriorPower.wedge R M r' r'' (exteriorPower.ιMulti R r' firstVec)
      = (LinearMap.toSpanSingleton R _ (exteriorPower.ιMulti R (r' + r'') fun j => e j)).comp
          ((e''.exteriorPowerTopEquiv : ⋀[R]^r'' M'' →ₗ[R] R).comp
            (exteriorPower.map r'' g)) := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span R r'' M)
    rintro _ ⟨v, rfl⟩
    simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
      LinearEquiv.coe_toLinearMap]
    rw [htuple v, exteriorPower.map_apply_ιMulti,
      e''.exteriorPowerTopEquiv_apply_ιMulti]
  have hb := LinearMap.congr_fun hext b
  simp only [LinearMap.comp_apply, LinearMap.toSpanSingleton_apply,
    LinearEquiv.coe_toLinearMap] at hb
  exact hb

/-- A tensor product of morphisms acts on a tensor of sections factorwise. -/
private theorem tensorHom_app_tmulRight {Y : Scheme.{u}} {F L F' L' : Y.Modules} (U : Y.Opens)
    (φ : F ⟶ F') (ψ : L ⟶ L') (e : Γ(L, U)) (t : Γ(F, U)) :
    AlgebraicGeometry.Scheme.Modules.Hom.app (φ ⊗ₘ ψ) U
        (AlgebraicGeometry.Scheme.Modules.tmulRight F e t) =
      AlgebraicGeometry.Scheme.Modules.tmulRight F'
        (AlgebraicGeometry.Scheme.Modules.Hom.app ψ U e)
        (AlgebraicGeometry.Scheme.Modules.Hom.app φ U t) := by
  have hWhiskerRightApp : ∀ {F F' L : Y.Modules} (φ : F ⟶ F') (e : Γ(L, U)) (t : Γ(F, U)),
      AlgebraicGeometry.Scheme.Modules.Hom.app (φ ▷ L) U
          (AlgebraicGeometry.Scheme.Modules.tmulRight F e t) =
        AlgebraicGeometry.Scheme.Modules.tmulRight F' e
          (AlgebraicGeometry.Scheme.Modules.Hom.app φ U t) := by
    intro F F' L φ e t
    rw [AlgebraicGeometry.Scheme.Modules.tmulRight_apply,
      AlgebraicGeometry.Scheme.Modules.tmulRight_apply]
    have h := congrArg (fun θ => θ.hom (t ⊗ₜ e))
      (Functor.LaxMonoidal.μ_natural_left
        (AlgebraicGeometry.Scheme.Modules.sectionsFunctor U) φ L)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    simp [AlgebraicGeometry.Scheme.Modules.Hom.app_apply] at h ⊢
    exact h.symm
  rw [tensorHom_def, AlgebraicGeometry.Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, hWhiskerRightApp,
    AlgebraicGeometry.Scheme.Modules.whiskerLeft_app_tmulRight]


/-- The exterior-power comparison sends a sheafified wedge to the sheafification unit
applied to the corresponding sectionwise wedge. -/
private theorem exteriorPowerIso_hom_app_exteriorPowerMk {Y : Scheme.{u}} (M : Y.Modules)
    (n : ℕ) (W : Y.Opens) (m : Fin n → Γ(M, W)) :
    AlgebraicGeometry.Scheme.Modules.Hom.app (SheafOfModules.exteriorPowerIso n M).hom W
        (M.exteriorPowerMk (Opposite.op W) m) =
      (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).obj)).unit.app
          ((PresheafOfModulesOfCommRing.exteriorPower (R := Y.sheaf.obj) n).obj M.val)).app
          (Opposite.op W)).hom
        (ModuleCat.exteriorPower.mk m :
          ((PresheafOfModulesOfCommRing.exteriorPower (R := Y.sheaf.obj) n).obj M.val).obj
            (Opposite.op W)) := by
  erw [AlgebraicGeometry.Scheme.Modules.Hom.app_apply]
  have hmk := SheafOfModules.exteriorPowerMk_def M (Opposite.op W) m
  rw [hmk]
  erw [← ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app, ← SheafOfModules.comp_val,
    Iso.inv_hom_id, SheafOfModules.id_val, ConcreteCategory.id_apply]


/-- The determinant isomorphism of a short exact sequence of locally framed sheaves is
compatible with exterior multiplication: wedging the subbundle frame with lifts of the quotient
frame agrees with applying the inverse determinant isomorphism. -/
@[blueprint "determinant_wedge_formula"]
theorem determinant_wedge_formula
    (Y : Scheme.{u})
    (r r' r'' : ℕ) (E' E E'' : Y.Modules)
    (f : E' ⟶ E) (g : E ⟶ E'') (hfg : f ≫ g = 0)
    (hr : r = r' + r'')
    (hseq : ShortComplex.ShortExact (ShortComplex.mk f g hfg))
    (hE' : ∃ (I : Type u) (U : I → Y.Opens),
      (Opens.grothendieckTopology Y).CoversTop U ∧
      ∀ i, Nonempty
        (SheafOfModules.free (ULift (Fin r')) ≅ E'.over (U i)))
    (hE : ∃ (I : Type u) (U : I → Y.Opens),
      (Opens.grothendieckTopology Y).CoversTop U ∧
      ∀ i, Nonempty
        (SheafOfModules.free (ULift (Fin r)) ≅ E.over (U i)))
    (hE'' : ∃ (I : Type u) (U : I → Y.Opens),
      (Opens.grothendieckTopology Y).CoversTop U ∧
      ∀ i, Nonempty
        (SheafOfModules.free (ULift (Fin r'')) ≅ E''.over (U i))) :
    letI : MonoidalCategory Y.Modules :=
      TauCeti.SheafOfModules.monoidalCategory Y.sheaf
    let D := (SheafOfModules.exteriorPower Y.sheaf r).obj E
    let D' := (SheafOfModules.exteriorPower Y.sheaf r').obj E'
    let D'' := (SheafOfModules.exteriorPower Y.sheaf r'').obj E''
    let degCast : (SheafOfModules.exteriorPower Y.sheaf (r' + r'')).obj E ≅ D :=
      eqToIso (congrArg (fun n => (SheafOfModules.exteriorPower Y.sheaf n).obj E) hr.symm)
    ∃ μ : D ≅ D' ⊗ D'',
      ((SheafOfModules.exteriorPower Y.sheaf r').map f ▷
          (SheafOfModules.exteriorPower Y.sheaf r'').obj E) ≫
        SheafOfModules.exteriorPowerMul E r' r'' ≫ degCast.hom =
      (D' ◁ (SheafOfModules.exteriorPower Y.sheaf r'').map g) ≫ μ.inv := by
  classical
  have hconstOf : ∀ {n : ℕ} {F : Y.Modules},
      (∃ (I : Type u) (U : I → Y.Opens),
        (Opens.grothendieckTopology Y).CoversTop U ∧
        ∀ i, Nonempty (SheafOfModules.free (ULift (Fin n)) ≅ F.over (U i))) →
      FlagModuli.HasConstantRank F n := by
    intro n F hF
    obtain ⟨I, U, hcov, he⟩ := hF
    have hopen : TopologicalSpace.IsOpenCover U := (Opens.coversTop_iff _ U).mp hcov
    exact HodgeAtoms.hasConstantRank_of_free_cover F n (fun x => by
      have hx : x ∈ ⨆ i, U i := by rw [hopen]; exact trivial
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      exact ⟨U i, hi, he i⟩)
  obtain ⟨hF', hconst'⟩ := hconstOf hE'
  obtain ⟨hF'', hconst''⟩ := hconstOf hE''
  let isoSE := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPowerShortExactIso
    (E := (⟨⟨E', hF'⟩, hconst'⟩ :
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y r'))
    (G := (⟨⟨E'', hF''⟩, hconst''⟩ :
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y r''))
    (M := E) (f := f) (g := g) (hz := hfg) hseq
  let degCast : (SheafOfModules.exteriorPower Y.sheaf (r' + r'')).obj E ≅
      (SheafOfModules.exteriorPower Y.sheaf r).obj E :=
    eqToIso (congrArg (fun n => (SheafOfModules.exteriorPower Y.sheaf n).obj E) hr.symm)
  have hMapMk : ∀ {n : ℕ} {F G : Y.Modules} (φ : F ⟶ G) (U : Y.Opens)
      (m : Fin n → Γ(F, U)),
      AlgebraicGeometry.Scheme.Modules.Hom.app
          ((SheafOfModules.exteriorPower Y.sheaf n).map φ) U
          (F.exteriorPowerSections U n (ModuleCat.exteriorPower.mk m)) =
        G.exteriorPowerSections U n
          (ModuleCat.exteriorPower.mk (φ.app U ∘ m)) := by
    intro n F G φ U m
    have hnat := F.exteriorPowerSections_naturality φ U n
    have happ : G.exteriorPowerSections U n
          (ModuleCat.exteriorPower.map
            ((AlgebraicGeometry.Scheme.Modules.sectionsFunctor U).map φ) n
            (ModuleCat.exteriorPower.mk m)) =
        (AlgebraicGeometry.Scheme.Modules.sectionsFunctor U).map
          ((SheafOfModules.exteriorPower Y.sheaf n).map φ)
          (F.exteriorPowerSections U n (ModuleCat.exteriorPower.mk m)) :=
      ConcreteCategory.congr_hom hnat (ModuleCat.exteriorPower.mk m)
    erw [ModuleCat.exteriorPower.map_mk] at happ
    exact happ.symm
  have hMulMk : ∀ (U : Y.Opens) (v : Fin r' → Γ(E, U)) (z : Fin r'' → Γ(E, U)),
      AlgebraicGeometry.Scheme.Modules.Hom.app
          (SheafOfModules.exteriorPowerMul E r' r'') U
          (AlgebraicGeometry.Scheme.Modules.tmulRight
            ((SheafOfModules.exteriorPower Y.sheaf r').obj E)
            (E.exteriorPowerSections U r'' (ModuleCat.exteriorPower.mk z))
            (E.exteriorPowerSections U r' (ModuleCat.exteriorPower.mk v))) =
        E.exteriorPowerSections U (r' + r'')
          (ModuleCat.exteriorPower.mk (Fin.append v z)) := by
    intro U v z
    exact HodgeAtoms.exteriorPowerMul_app_tmulRight_wedge E r' r'' U v z
  have hpure : ∀ (U : Y.Opens) (v : Fin r' → Γ(E', U)) (z : Fin r'' → Γ(E, U)),
      AlgebraicGeometry.Scheme.Modules.Hom.app
          (((SheafOfModules.exteriorPower Y.sheaf r').map f ▷
              (SheafOfModules.exteriorPower Y.sheaf r'').obj E) ≫
            SheafOfModules.exteriorPowerMul E r' r'') U
          (AlgebraicGeometry.Scheme.Modules.tmulRight
            ((SheafOfModules.exteriorPower Y.sheaf r').obj E')
            (E.exteriorPowerSections U r'' (ModuleCat.exteriorPower.mk z))
            (E'.exteriorPowerSections U r' (ModuleCat.exteriorPower.mk v))) =
        AlgebraicGeometry.Scheme.Modules.Hom.app
          (((SheafOfModules.exteriorPower Y.sheaf r').obj E' ◁
              (SheafOfModules.exteriorPower Y.sheaf r'').map g) ≫ isoSE.hom) U
          (AlgebraicGeometry.Scheme.Modules.tmulRight
            ((SheafOfModules.exteriorPower Y.sheaf r').obj E')
            (E.exteriorPowerSections U r'' (ModuleCat.exteriorPower.mk z))
            (E'.exteriorPowerSections U r' (ModuleCat.exteriorPower.mk v))) := by
    intro U v z
    have hcomp : ∀ {A B C : Y.Modules} (φ : A ⟶ B) (ψ : B ⟶ C) (s : Γ(A, U)),
        AlgebraicGeometry.Scheme.Modules.Hom.app (φ ≫ ψ) U s =
          AlgebraicGeometry.Scheme.Modules.Hom.app ψ U
            (AlgebraicGeometry.Scheme.Modules.Hom.app φ U s) :=
      fun φ ψ s => rfl
    have hR : AlgebraicGeometry.Scheme.Modules.Hom.app isoSE.hom U
          (AlgebraicGeometry.Scheme.Modules.tmulRight
            ((SheafOfModules.exteriorPower Y.sheaf r').obj E')
            (E''.exteriorPowerSections U r''
              (ModuleCat.exteriorPower.mk (g.app U ∘ z)))
            (E'.exteriorPowerSections U r' (ModuleCat.exteriorPower.mk v))) =
        E.exteriorPowerSections U (r' + r'')
          (ModuleCat.exteriorPower.mk (Fin.append (f.app U ∘ v) z)) :=
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.exteriorPowerShortExactIso_hom_app
        (E := (⟨⟨E', hF'⟩, hconst'⟩ :
          TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y r'))
        (G := (⟨⟨E'', hF''⟩, hconst''⟩ :
          TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank Y r''))
        (M := E) (f := f) (g := g) (hz := hfg) hseq v z
    have hL : AlgebraicGeometry.Scheme.Modules.Hom.app
          (((SheafOfModules.exteriorPower Y.sheaf r').map f ▷
              (SheafOfModules.exteriorPower Y.sheaf r'').obj E) ≫
            SheafOfModules.exteriorPowerMul E r' r'') U
          (AlgebraicGeometry.Scheme.Modules.tmulRight
            ((SheafOfModules.exteriorPower Y.sheaf r').obj E')
            (E.exteriorPowerSections U r'' (ModuleCat.exteriorPower.mk z))
            (E'.exteriorPowerSections U r' (ModuleCat.exteriorPower.mk v))) =
        E.exteriorPowerSections U (r' + r'')
          (ModuleCat.exteriorPower.mk (Fin.append (f.app U ∘ v) z)) := by
      have hw : AlgebraicGeometry.Scheme.Modules.Hom.app
            ((SheafOfModules.exteriorPower Y.sheaf r').map f ▷
              (SheafOfModules.exteriorPower Y.sheaf r'').obj E) U
            (AlgebraicGeometry.Scheme.Modules.tmulRight
              ((SheafOfModules.exteriorPower Y.sheaf r').obj E')
              (E.exteriorPowerSections U r'' (ModuleCat.exteriorPower.mk z))
              (E'.exteriorPowerSections U r' (ModuleCat.exteriorPower.mk v))) =
          AlgebraicGeometry.Scheme.Modules.tmulRight
            ((SheafOfModules.exteriorPower Y.sheaf r').obj E)
            (E.exteriorPowerSections U r'' (ModuleCat.exteriorPower.mk z))
            (AlgebraicGeometry.Scheme.Modules.Hom.app
              ((SheafOfModules.exteriorPower Y.sheaf r').map f) U
              (E'.exteriorPowerSections U r' (ModuleCat.exteriorPower.mk v))) := by
        erw [← CategoryTheory.MonoidalCategory.tensorHom_id]
        erw [tensorHom_app_tmulRight]
        erw [AlgebraicGeometry.Scheme.Modules.Hom.id_app,
          ConcreteCategory.id_apply]
      erw [hcomp, hw, hMapMk f U v, hMulMk U (f.app U ∘ v) z]
      exact rfl
    have hR2 : AlgebraicGeometry.Scheme.Modules.Hom.app
          (((SheafOfModules.exteriorPower Y.sheaf r').obj E' ◁
              (SheafOfModules.exteriorPower Y.sheaf r'').map g) ≫ isoSE.hom) U
          (AlgebraicGeometry.Scheme.Modules.tmulRight
            ((SheafOfModules.exteriorPower Y.sheaf r').obj E')
            (E.exteriorPowerSections U r'' (ModuleCat.exteriorPower.mk z))
            (E'.exteriorPowerSections U r' (ModuleCat.exteriorPower.mk v))) =
        E.exteriorPowerSections U (r' + r'')
          (ModuleCat.exteriorPower.mk (Fin.append (f.app U ∘ v) z)) := by
      erw [hcomp, AlgebraicGeometry.Scheme.Modules.whiskerLeft_app_tmulRight,
        hMapMk g U z, hR]
    erw [hL, hR2]
  have hcore : ((SheafOfModules.exteriorPower Y.sheaf r').map f ▷
        (SheafOfModules.exteriorPower Y.sheaf r'').obj E) ≫
        SheafOfModules.exteriorPowerMul E r' r'' =
      ((SheafOfModules.exteriorPower Y.sheaf r').obj E' ◁
        (SheafOfModules.exteriorPower Y.sheaf r'').map g) ≫ isoSE.hom := by
    haveI : E'.IsQuasicoherent :=
      AlgebraicGeometry.Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree E' hF'
    haveI : E.IsQuasicoherent :=
      AlgebraicGeometry.Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree E
        (hconstOf hE).1
    haveI : E'.IsLocallyFree := hF'.1
    haveI : E'.IsFinitePresentation := hF'.2
    haveI : E.IsLocallyFree := (hconstOf hE).1.1
    haveI : E.IsFinitePresentation := (hconstOf hE).1.2
    have hBbasis : TopologicalSpace.Opens.IsBasis
        (Set.range (fun V : Y.affineOpens => V.val)) := by
      simpa using Y.isBasis_affineOpens
    apply TauCeti.SheafOfModules.hom_ext_of_isBasis hBbasis
    intro V s
    change AlgebraicGeometry.Scheme.Modules.Hom.app
        (((SheafOfModules.exteriorPower Y.sheaf r').map f ▷
            (SheafOfModules.exteriorPower Y.sheaf r'').obj E) ≫
          SheafOfModules.exteriorPowerMul E r' r'') V.val s =
      AlgebraicGeometry.Scheme.Modules.Hom.app
        (((SheafOfModules.exteriorPower Y.sheaf r').obj E' ◁
            (SheafOfModules.exteriorPower Y.sheaf r'').map g) ≫ isoSE.hom) V.val s
    have hV : AlgebraicGeometry.IsAffineOpen V.val := V.property
    let e1 : ((⋀[Γ(Y, V.val)]^r' Γ(E', V.val)) ⊗[Γ(Y, V.val)] (⋀[Γ(Y, V.val)]^r'' Γ(E, V.val))) ≃ₗ[Γ(Y, V.val)]
        Γ(((SheafOfModules.exteriorPower Y.sheaf r').obj E' ⊗
          (SheafOfModules.exteriorPower Y.sheaf r'').obj E), V.val) :=
      (TensorProduct.congr (E'.exteriorPowerSectionsEquiv hV r')
        (E.exteriorPowerSectionsEquiv hV r'')).trans
        (LinearEquiv.ofBijective _
          (AlgebraicGeometry.Scheme.Modules.bijective_μ_sectionsFunctor
            ((SheafOfModules.exteriorPower Y.sheaf r').obj E')
            ((SheafOfModules.exteriorPower Y.sheaf r'').obj E) hV))
    have he1 : ∀ (v : Fin r' → Γ(E', V.val)) (z : Fin r'' → Γ(E, V.val)),
        e1 (ModuleCat.exteriorPower.mk v ⊗ₜ[Γ(Y, V.val)] ModuleCat.exteriorPower.mk z) =
          AlgebraicGeometry.Scheme.Modules.tmulRight
            ((SheafOfModules.exteriorPower Y.sheaf r').obj E')
            (E.exteriorPowerSections V.val r'' (ModuleCat.exteriorPower.mk z))
            (E'.exteriorPowerSections V.val r' (ModuleCat.exteriorPower.mk v)) := by
      intro v z
      erw [AlgebraicGeometry.Scheme.Modules.tmulRight_apply]
      exact congrArg
        (Functor.LaxMonoidal.μ (AlgebraicGeometry.Scheme.Modules.sectionsFunctor V.val) _ _).hom
        ((TensorProduct.congr_tmul _ _ _ _).trans
          (congrArg₂ (· ⊗ₜ[Γ(Y, V.val)] ·)
            (E'.exteriorPowerSectionsEquiv_apply hV r' _)
            (E.exteriorPowerSectionsEquiv_apply hV r'' _)))
    have hall : ∀ t : (⋀[Γ(Y, V.val)]^r' Γ(E', V.val)) ⊗[Γ(Y, V.val)] (⋀[Γ(Y, V.val)]^r'' Γ(E, V.val)),
        AlgebraicGeometry.Scheme.Modules.Hom.app
            (((SheafOfModules.exteriorPower Y.sheaf r').map f ▷
                (SheafOfModules.exteriorPower Y.sheaf r'').obj E) ≫
              SheafOfModules.exteriorPowerMul E r' r'') V.val (e1 t) =
          AlgebraicGeometry.Scheme.Modules.Hom.app
            (((SheafOfModules.exteriorPower Y.sheaf r').obj E' ◁
                (SheafOfModules.exteriorPower Y.sheaf r'').map g) ≫ isoSE.hom) V.val
            (e1 t) := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul a b =>
        have ha : a ∈ Submodule.span Γ(Y, V.val)
            (Set.range (exteriorPower.ιMulti Γ(Y, V.val) r')) := by
          rw [exteriorPower.ιMulti_span]; exact Submodule.mem_top
        induction ha using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨v, rfl⟩ := hx
          have hb : b ∈ Submodule.span Γ(Y, V.val)
              (Set.range (exteriorPower.ιMulti Γ(Y, V.val) r'')) := by
            rw [exteriorPower.ιMulti_span]; exact Submodule.mem_top
          induction hb using Submodule.span_induction with
          | mem y hy =>
            obtain ⟨z, rfl⟩ := hy
            erw [he1 v z]
            exact hpure V.val v z
          | zero => simp
          | add y₁ y₂ _ _ ih1 ih2 => simp [TensorProduct.tmul_add, ih1, ih2]
          | smul r y _ ih =>
            erw [TensorProduct.tmul_smul, map_smul,
              AlgebraicGeometry.Scheme.Modules.Hom.app_smul,
              AlgebraicGeometry.Scheme.Modules.Hom.app_smul, ih]
        | zero => simp
        | add x y _ _ ihx ihy => simp [TensorProduct.add_tmul, ihx, ihy]
        | smul r x _ ih =>
          erw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul,
            AlgebraicGeometry.Scheme.Modules.Hom.app_smul,
            AlgebraicGeometry.Scheme.Modules.Hom.app_smul, ih]
      | add x y hx hy => simp only [map_add, hx, hy]
    have hfin := hall (e1.symm s)
    erw [LinearEquiv.apply_symm_apply] at hfin
    exact hfin
  show ∃ μ : (SheafOfModules.exteriorPower Y.sheaf r).obj E ≅
      (SheafOfModules.exteriorPower Y.sheaf r').obj E' ⊗
        (SheafOfModules.exteriorPower Y.sheaf r'').obj E'',
    ((SheafOfModules.exteriorPower Y.sheaf r').map f ▷
        (SheafOfModules.exteriorPower Y.sheaf r'').obj E) ≫
        SheafOfModules.exteriorPowerMul E r' r'' ≫ degCast.hom =
      ((SheafOfModules.exteriorPower Y.sheaf r').obj E' ◁
        (SheafOfModules.exteriorPower Y.sheaf r'').map g) ≫ μ.inv
  refine ⟨degCast.symm ≪≫ isoSE.symm, ?_⟩
  have hinv : (degCast.symm ≪≫ isoSE.symm).inv = isoSE.hom ≫ degCast.hom := rfl
  calc ((SheafOfModules.exteriorPower Y.sheaf r').map f ▷
          (SheafOfModules.exteriorPower Y.sheaf r'').obj E) ≫
          SheafOfModules.exteriorPowerMul E r' r'' ≫ degCast.hom
      = (((SheafOfModules.exteriorPower Y.sheaf r').map f ▷
            (SheafOfModules.exteriorPower Y.sheaf r'').obj E) ≫
          SheafOfModules.exteriorPowerMul E r' r'') ≫ degCast.hom :=
        (CategoryTheory.Category.assoc _ _ _).symm
    _ = (((SheafOfModules.exteriorPower Y.sheaf r').obj E' ◁
            (SheafOfModules.exteriorPower Y.sheaf r'').map g) ≫ isoSE.hom) ≫
          degCast.hom := by rw [hcore]
    _ = ((SheafOfModules.exteriorPower Y.sheaf r').obj E' ◁
            (SheafOfModules.exteriorPower Y.sheaf r'').map g) ≫
          (isoSE.hom ≫ degCast.hom) :=
        CategoryTheory.Category.assoc _ _ _
    _ = ((SheafOfModules.exteriorPower Y.sheaf r').obj E' ◁
            (SheafOfModules.exteriorPower Y.sheaf r'').map g) ≫
          (degCast.symm ≪≫ isoSE.symm).inv :=
        congrArg _ hinv.symm

end HodgeAtoms
