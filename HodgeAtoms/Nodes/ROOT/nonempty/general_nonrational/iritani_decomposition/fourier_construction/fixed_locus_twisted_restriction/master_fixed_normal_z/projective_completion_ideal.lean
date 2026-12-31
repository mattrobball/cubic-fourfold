module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.projective_completion_conormal_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.projective_completion_graph_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.projective_completion_section_unique_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.pairing_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.image_ideal_epi
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory Scheme.Modules Opposite
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms

set_option quotPrecheck false

local notation "pback" => Scheme.Modules.pullback

theorem projectiveCompletion_pairingIdeal_epi {Z : Scheme.{0}} (C : FiniteLocallyFreeSheaf Z)
    (hE : Scheme.Modules.isFiniteLocallyFree Z ((ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules))
    (s : Z ⟶ Scheme.Modules.projectiveBundle
      ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z)).obj : Z.Modules))
    [IsClosedImmersion s]
    (hs : s ≫ Scheme.Modules.projectiveBundleπ
      ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z)).obj : Z.Modules) = 𝟙 Z)
    (hN0 : (pback s).map
      (Stack.schemeTautologicalIncl (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z) ≫
        (pback (Scheme.Modules.projectiveBundleπ
          ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
            FiniteLocallyFreeSheaf Z)).obj : Z.Modules))).map biprod.fst) = 0)
    (hOiso : IsIso ((pback s).map
      (Stack.schemeTautologicalIncl (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
        FiniteLocallyFreeSheaf Z) ≫
        (pback (Scheme.Modules.projectiveBundleπ
          ((Stack.dualQuasicoherent (⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩ :
            FiniteLocallyFreeSheaf Z)).obj : Z.Modules))).map biprod.snd))) :
    let Eflf : FiniteLocallyFreeSheaf Z := ⟨(ihom C.obj).obj (𝟙_ Z.Modules) ⊞ 𝟙_ Z.Modules, hE⟩
    let G := Stack.dualQuasicoherent Eflf
    let p := Scheme.Modules.projectiveBundleπ (G.obj : Z.Modules)
    let tline := Stack.schemeTautologicalLine G
    let projN : tline.obj ⟶ (pback p).obj ((ihom C.obj).obj (𝟙_ Z.Modules)) :=
      Stack.schemeTautologicalIncl Eflf ≫ (pback p).map biprod.fst
    let φ : (pback p).obj C.obj ⊗ tline.obj ⟶
        𝟙_ (Scheme.Modules.projectiveBundle (G.obj : Z.Modules)).Modules :=
      ((pback p).obj C.obj ◁ projN) ≫
        inv (Functor.OplaxMonoidal.δ (pback p) C.obj ((ihom C.obj).obj (𝟙_ Z.Modules))) ≫
        (pback p).map ((ihom.ev C.obj).app (𝟙_ Z.Modules)) ≫
        (Scheme.Modules.pullbackObjUnitIso p).hom
    ∀ k : (pback p).obj C.obj ⊗ tline.obj ⟶ s.ker.sheaf,
      k ≫ s.ker.sheafι = φ → Epi k := by
  intro E G p tline projN φ k hk
  let M := (pback p).obj C.obj ⊗ tline.obj
  have : M.IsQuasicoherent := by
    apply Scheme.Modules.isQuasicoherent_tensorObj
  refine epi_of_imageIdealSheaf_factor s M φ k hk ?_
  intro Y t ht
  have hz := pullback_proj_zero_of_eval_zero p t C projN ht
  let b := t ≫ p
  have hbs : (pback (b ≫ s)).map projN = 0 := by
    have hnat := (Scheme.Modules.pullbackComp b s).hom.naturality projN
    dsimp only [Functor.comp_map] at hnat
    rw [show (pback s).map projN = 0 from hN0, Functor.map_zero, zero_comp] at hnat
    exact (cancel_epi ((Scheme.Modules.pullbackComp b s).hom.app tline.obj)).mp
      (hnat.symm.trans comp_zero.symm)
  let L : FiniteLocallyFreeSheaf Z :=
    ⟨(ihom C.obj).obj (𝟙_ Z.Modules), by rw [← FiniteLocallyFreeSheaf.dual_obj]; exact C.dual.property⟩
  let q : E ⟶ L := ObjectProperty.homMk biprod.fst
  obtain ⟨f, hf⟩ := projectiveCompletion_graph_zero b q
  obtain ⟨u, hu, hzu, huf⟩ := hf t rfl hz
  obtain ⟨v, hv, hzv, hvf⟩ := hf (b ≫ s) (by rw [Category.assoc, show s ≫ p = 𝟙 Z from hs, Category.comp_id]) hbs
  have huv := projectiveCompletion_section_unique_pullback b L hE u v hu hv hzu hzv
  exact ⟨b, hvf.symm.trans ((congrArg (· ≫ f) huv.symm).trans huf)⟩

end HodgeAtoms
