module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotient
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.dualQuasicoherent
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_zero_incl_a
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.dual_weight_support
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl.api
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.Rank
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.EpiIso
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_zero_incl_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.projective_completion_pullback_proj_helpers

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory Scheme.Modules Opposite
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "pback" => Scheme.Modules.pullback

theorem quotient_isIso_iff_transport {T P P' : Scheme.{0}} (e : P ⟶ P')
    (π' : P' ⟶ T) (π : P ⟶ T) (he : e ≫ π' = π) (s : T ⟶ P) {N D : T.Modules} {O' : P'.Modules}
    (U : (pback π').obj D ⟶ O') (Q : (pback π).obj D ⟶ (pback e).obj O')
    (hQ : Q = (pullbackCongr he.symm).hom.app D ≫
      (pullbackComp e π').inv.app D ≫ (pback e).map U) (k : N ⟶ D) :
    IsIso ((pback s).map ((pback π).map k ≫ Q)) ↔
      IsIso ((pback (s ≫ e)).map ((pback π').map k ≫ U)) := by
  have hn1 := (pullbackCongr he.symm).hom.naturality k
  have hn2 := (pullbackComp e π').inv.naturality k
  have hn := (pullbackComp s e).hom.naturality ((pback π').map k ≫ U)
  dsimp only [Functor.comp_map] at hn2 hn
  rw [hQ, reassoc_of% hn1, reassoc_of% hn2, ← Functor.map_comp (pback e),
    Functor.map_comp (pback s), isIso_comp_left_iff, Functor.map_comp (pback s),
    isIso_comp_left_iff, ← isIso_comp_right_iff _ ((pullbackComp s e).hom.app O'),
    hn, isIso_comp_left_iff]

/-- If the Rees quotient on `D ≅ P(C^∨ ⊞ 𝒪_Z)` is an epimorphism whose pullback along a section
`s` kills the `C` summand and has trivial target, then the pulled-back tautological inclusion
vanishes on the `C^∨` summand and is an isomorphism on the `𝒪_Z` summand. -/
theorem pullback_projN_zero_and_projO_iso {Z D : Scheme.{0}}
    (C : FiniteLocallyFreeSheaf Z)
    (hE : Scheme.Modules.isFiniteLocallyFree Z ((ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules))
    (eHat : D ≅ Scheme.Modules.projectiveBundle
      ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z)).obj : Z.Modules))
    (πZ : D ⟶ Z)
    (hp : eHat.hom ≫ Scheme.Modules.projectiveBundleπ
      ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z)).obj : Z.Modules) = πZ)
    (s : Z ⟶ D) (hsπ : s ≫ πZ = 𝟙 Z)
    (Mobj : D.Modules)
    (reesQuot : (pback πZ).obj ((FiniteLocallyFreeSheaf.dual
      (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z)).obj) ⟶ Mobj)
    (hEpi : Epi reesQuot)
    (iso : Mobj ≅ ((InvertibleSheaf.pullback eHat.hom).obj
      (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent
        (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ : FiniteLocallyFreeSheaf Z)))).obj)
    (hrees_serre : reesQuot ≫ iso.hom =
      (Scheme.Modules.pullbackCongr hp.symm).hom.app _ ≫
        (Scheme.Modules.pullbackComp eHat.hom
          (Scheme.Modules.projectiveBundleπ
            ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
              FiniteLocallyFreeSheaf Z)).obj : Z.Modules))).inv.app _ ≫
        (pback eHat.hom).map (Stack.schemeDegreeOneQuotient
          (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ : FiniteLocallyFreeSheaf Z)))
    (hN_rees : (pback s).map
      ((pback πZ).map
        (C.evalIso.hom.hom ≫
          (MonoidalClosed.pre (biprod.fst (X := (ihom C.obj).obj (𝟙_ Z.Modules))
            (Y := 𝟙_ Z.Modules))).app (𝟙_ Z.Modules)) ≫ reesQuot) = 0)
    (eM : (pback s).obj Mobj ≅ 𝟙_ Z.Modules) :
    let Eflf : FiniteLocallyFreeSheaf Z := ⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩
    let p := Scheme.Modules.projectiveBundleπ ((Stack.dualQuasicoherent Eflf).obj : Z.Modules)
    let sG := s ≫ eHat.hom
    (pback sG).map (Stack.schemeTautologicalIncl Eflf ≫ (pback p).map biprod.fst) = 0 ∧
    IsIso ((pback sG).map (Stack.schemeTautologicalIncl Eflf ≫ (pback p).map biprod.snd)) := by
  intro Eflf p sG
  let N : Z.Modules := (ihom C.obj).obj (𝟙_ Z.Modules)
  let G : Z.Modules := Eflf.dual.obj
  have hsG : sG ≫ p = 𝟙 Z := by
    dsimp only [sG]
    rw [Category.assoc, hp, hsπ]
  let R : (pback πZ).obj G ⟶ (pback eHat.hom).obj
      (Stack.schemeTautologicalO1 (Stack.dualQuasicoherent Eflf)).obj := reesQuot ≫ iso.hom
  have hR : R = (pullbackCongr hp.symm).hom.app G ≫
      (pullbackComp eHat.hom p).inv.app G ≫ (pback eHat.hom).map
        (Stack.schemeDegreeOneQuotient Eflf) := hrees_serre
  have hfst_rees0 : (pback s).map
      ((pback πZ).map ((MonoidalClosed.pre (biprod.fst (X := N)
        (Y := 𝟙_ Z.Modules))).app (𝟙_ Z.Modules)) ≫ reesQuot) = 0 := by
    have h1 : (pback s).map ((pback πZ).map C.evalIso.hom.hom) ≫
        (pback s).map ((pback πZ).map ((MonoidalClosed.pre (biprod.fst
          (X := N) (Y := 𝟙_ Z.Modules))).app (𝟙_ Z.Modules)) ≫ reesQuot) = 0 := by
      rw [← Functor.map_comp, ← Category.assoc, ← Functor.map_comp]
      exact hN_rees
    have : IsIso ((pback s).map ((pback πZ).map C.evalIso.hom.hom)) := inferInstance
    exact (cancel_epi ((pback s).map ((pback πZ).map C.evalIso.hom.hom))).mp (h1.trans (comp_zero).symm)
  have hN_zero : (pback sG).map (Stack.schemeTautologicalIncl Eflf ≫ (pback p).map biprod.fst) = 0 := by
    let qN : Eflf ⟶ C.dual := ObjectProperty.homMk biprod.fst
    have hrhs : (pback sG).map ((pback p).map (FiniteLocallyFreeSheaf.dualFunctor.map qN.op).hom ≫
        Stack.schemeDegreeOneQuotient Eflf) = 0 := by
      have hz := Stack.quotient_eq_zero_iff_transport_eqToHom eHat.hom p πZ hp s
        (Stack.schemeDegreeOneQuotient Eflf) rfl R
        (by rw [eqToHom_refl, Category.comp_id]; exact hR)
        (FiniteLocallyFreeSheaf.dualFunctor.map qN.op).hom
      refine hz.mp ?_
      have hqN : (FiniteLocallyFreeSheaf.dualFunctor.map qN.op).hom =
          (MonoidalClosed.pre (biprod.fst (X := N)
            (Y := 𝟙_ Z.Modules))).app (𝟙_ Z.Modules) :=
        FiniteLocallyFreeSheaf.dualFunctor_map_hom qN.op
      dsimp only [R]
      erw [hqN, ← Category.assoc, Functor.map_comp, hfst_rees0, zero_comp]
    have hlhs := (Stack.schemeTautologicalIncl_comp_eq_zero_iff_degreeOne qN sG hsG).mpr hrhs
    have hnat_comp := (Scheme.Modules.pullbackComp sG p).hom.naturality
      (biprod.fst : N ⊞ 𝟙_ Z.Modules ⟶ N)
    have hnat_congr := (Scheme.Modules.pullbackCongr hsG).hom.naturality
      (biprod.fst : N ⊞ 𝟙_ Z.Modules ⟶ N)
    have hnat_id := (Scheme.Modules.pullbackId Z).hom.naturality
      (biprod.fst : N ⊞ 𝟙_ Z.Modules ⟶ N)
    dsimp only [Functor.id_map] at hnat_id
    dsimp only [Functor.comp_map] at hnat_comp
    have hcomb : (pback sG).map (Stack.schemeTautologicalIncl Eflf ≫ (pback p).map biprod.fst) ≫
        (Scheme.Modules.pullbackComp sG p).hom.app N ≫
        (Scheme.Modules.pullbackCongr hsG).hom.app N ≫
        (Scheme.Modules.pullbackId Z).hom.app N = 0 := by
      erw [Functor.map_comp, Category.assoc, reassoc_of% hnat_comp, reassoc_of% hnat_congr, hnat_id]
      exact hlhs
    have : IsIso ((Scheme.Modules.pullbackComp sG p).hom.app N ≫
        (Scheme.Modules.pullbackCongr hsG).hom.app N ≫
        (Scheme.Modules.pullbackId Z).hom.app N) := inferInstance
    exact (cancel_mono _).mp (hcomb.trans (zero_comp).symm)
  have hsnd_rees_epi : Epi ((pback s).map
      ((pback πZ).map ((MonoidalClosed.pre (biprod.snd (X := N)
        (Y := 𝟙_ Z.Modules))).app (𝟙_ Z.Modules)) ≫ reesQuot)) := by
    have hsum : (MonoidalClosed.pre (biprod.inl (X := N)
          (Y := 𝟙_ Z.Modules))).app (𝟙_ Z.Modules) ≫
        (MonoidalClosed.pre (biprod.fst (X := N)
          (Y := 𝟙_ Z.Modules))).app (𝟙_ Z.Modules) +
        (MonoidalClosed.pre (biprod.inr (X := N)
          (Y := 𝟙_ Z.Modules))).app (𝟙_ Z.Modules) ≫
        (MonoidalClosed.pre (biprod.snd (X := N)
          (Y := 𝟙_ Z.Modules))).app (𝟙_ Z.Modules) = 𝟙 G := by
      have hc1 : (MonoidalClosed.pre (biprod.inl (X := N)
            (Y := 𝟙_ Z.Modules))).app (𝟙_ Z.Modules) ≫
          (MonoidalClosed.pre (biprod.fst (X := N)
            (Y := 𝟙_ Z.Modules))).app (𝟙_ Z.Modules) =
          (MonoidalClosed.pre (biprod.fst ≫ biprod.inl)).app (𝟙_ Z.Modules) := by
        rw [MonoidalClosed.pre_map]; rfl
      have hc2 : (MonoidalClosed.pre (biprod.inr (X := N)
            (Y := 𝟙_ Z.Modules))).app (𝟙_ Z.Modules) ≫
          (MonoidalClosed.pre (biprod.snd (X := N)
            (Y := 𝟙_ Z.Modules))).app (𝟙_ Z.Modules) =
          (MonoidalClosed.pre (biprod.snd ≫ biprod.inr)).app (𝟙_ Z.Modules) := by
        rw [MonoidalClosed.pre_map]; rfl
      rw [hc1, hc2, ← HodgeAtoms.pre_add_app_unit, biprod.total]
      have hid := congrArg (fun t => t.app (𝟙_ Z.Modules)) (MonoidalClosed.pre_id (N ⊞ 𝟙_ Z.Modules))
      exact hid
    have hfac : (pback s).map ((pback πZ).map
          ((MonoidalClosed.pre (biprod.inr (X := N)
            (Y := 𝟙_ Z.Modules))).app (𝟙_ Z.Modules))) ≫
        (pback s).map ((pback πZ).map
          ((MonoidalClosed.pre (biprod.snd (X := N)
            (Y := 𝟙_ Z.Modules))).app (𝟙_ Z.Modules)) ≫ reesQuot) =
        (pback s).map reesQuot := by
      have h1 : (pback s).map ((pback πZ).map (𝟙 G) ≫ reesQuot) = (pback s).map reesQuot := by
        rw [CategoryTheory.Functor.map_id, Category.id_comp]
      rw [← h1, ← hsum, Functor.map_add, Preadditive.add_comp, Functor.map_add]
      have hL : (pback s).map ((pback πZ).map
            ((MonoidalClosed.pre (biprod.inl (X := N)
              (Y := 𝟙_ Z.Modules))).app (𝟙_ Z.Modules) ≫
            (MonoidalClosed.pre (biprod.fst (X := N)
              (Y := 𝟙_ Z.Modules))).app (𝟙_ Z.Modules)) ≫ reesQuot) = 0 := by
        rw [Functor.map_comp (pback πZ), Category.assoc, Functor.map_comp (pback s),
          hfst_rees0, comp_zero]
      rw [hL, zero_add, Functor.map_comp (pback πZ), Category.assoc]
      simp only [Functor.map_comp]
    have : PreservesColimits (pback s) :=
      (Scheme.Modules.pullbackPushforwardAdjunction s).leftAdjoint_preservesColimits
    have : Epi ((pback s).map reesQuot) := inferInstance
    exact epi_of_epi_fac hfac
  have hsnd_rees_iso : IsIso ((pback s).map
      ((pback πZ).map ((MonoidalClosed.pre (biprod.snd (X := N)
        (Y := 𝟙_ Z.Modules))).app (𝟙_ Z.Modules)) ≫ reesQuot)) := by
    let U : Z.Modules := 𝟙_ Z.Modules
    let DU : Z.Modules := (ihom U).obj U
    let eDualUnit : DU ≅ U := MonoidalClosed.unitIsoSelf U
    let eSrc : (pback s).obj ((pback πZ).obj DU) ≅ U :=
      (Scheme.Modules.pullbackComp s πZ).app _ ≪≫
      (Scheme.Modules.pullbackCongr hsπ).app _ ≪≫
      (Scheme.Modules.pullbackId Z).app _ ≪≫ eDualUnit
    have hR1 : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
        ((pback s).obj ((pback πZ).obj DU)) 1 :=
      Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso eSrc.symm
        (Stacks.AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_unit Z)
    have hR2 : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
        ((pback s).obj Mobj) 1 :=
      Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso eM.symm
        (Stacks.AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_unit Z)
    exact Stacks.AlgebraicGeometry.SheafOfModules.isIso_of_epi_of_isFiniteLocallyFreeOfRank _ 1
  have hO_iso : IsIso ((pback sG).map (Stack.schemeTautologicalIncl Eflf ≫ (pback p).map biprod.snd)) := by
    let Oflf : FiniteLocallyFreeSheaf Z := 𝟙_ (FiniteLocallyFreeSheaf Z)
    let qO : Eflf ⟶ Oflf := ObjectProperty.homMk biprod.snd
    have hcomp_Q_iso : IsIso ((pback sG).map
        ((pback p).map (FiniteLocallyFreeSheaf.dualFunctor.map qO.op).hom ≫
          Stack.schemeDegreeOneQuotient Eflf)) := by
      refine (quotient_isIso_iff_transport eHat.hom p πZ hp s
        (Stack.schemeDegreeOneQuotient Eflf) R hR
        (FiniteLocallyFreeSheaf.dualFunctor.map qO.op).hom).mp ?_
      have hqO : (FiniteLocallyFreeSheaf.dualFunctor.map qO.op).hom =
          (MonoidalClosed.pre (biprod.snd (X := N)
            (Y := 𝟙_ Z.Modules))).app (𝟙_ Z.Modules) :=
        FiniteLocallyFreeSheaf.dualFunctor_map_hom qO.op
      dsimp only [R]
      erw [hqO, ← Category.assoc, Functor.map_comp]
      exact IsIso.comp_isIso' hsnd_rees_iso ((pback s).map_isIso iso.hom)
    exact pullback_tautologicalIncl_comp_isIso_of_degreeOne Eflf Oflf qO sG hcomp_Q_iso
  exact ⟨hN_zero, hO_iso⟩

end HodgeAtoms
