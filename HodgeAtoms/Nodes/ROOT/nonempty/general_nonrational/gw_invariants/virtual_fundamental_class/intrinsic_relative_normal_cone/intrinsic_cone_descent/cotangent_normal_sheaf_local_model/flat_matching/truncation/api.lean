module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentKernelInSourceRing
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentKernelInQuotientRing
import StacksFrontier.CategoryTheory.Sites.Modules.ConormalInverseImage
import StacksFrontier.AlgebraicGeometry.Topologies.CoherentKernelOnSite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_conormal_homology

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open Stacks.Sites.Conormal
open Stacks.Sheaves.RingedToposModules

namespace HodgeAtoms.Stack

/-- Representing maps out of the kernel after restriction of scalars
identifies the conormal object with extension of scalars on the kernel. -/
theorem cotangentConormalIsoOfAdjunction {D E : Type*} [Category* D] [Category* E]
    {F : D ⥤ E} {G : E ⥤ D} (adj : F ⊣ G) {K I : D} (k : K ≅ I)
    {M : E} (h : ∀ Z : E, (M ⟶ Z) ≃ (I ⟶ G.obj Z))
    (hn : ∀ (Z Z' : E) (a : M ⟶ Z) (γ : Z ⟶ Z'),
      h Z' (a ≫ γ) = h Z a ≫ G.map γ) :
    ∃ x : M ≅ F.obj K, k.hom ≫ h _ x.hom = adj.unit.app K := by
  let e : ∀ Z : E, (M ⟶ Z) ≃ (F.obj K ⟶ Z) := fun Z =>
    (h Z).trans ((Iso.homCongr k.symm (Iso.refl _)).trans (adj.homEquiv K Z).symm)
  have he : NaturalHomEquiv e := by
    intro Z Z' a γ
    simp only [e, Equiv.trans_apply, Iso.homCongr_apply, Iso.symm_inv,
      Iso.refl_hom, Category.comp_id, hn, ← adj.homEquiv_naturality_right_symm,
      Category.assoc]
  let x := isoOfNaturalHomEquiv e he
  refine ⟨x, ?_⟩
  have hx : e _ x.hom = 𝟙 _ := (e _).apply_symm_apply _
  apply (adj.homEquiv K (F.obj K)).symm.injective
  simpa [e, Iso.homCongr_apply] using hx

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf τ CommRingCat.{w}} (φ : A ⟶ B)

set_option backward.isDefEq.respectTransparency false in
/-- The conormal class of a kernel section agrees with the extension
of scalars unit under the degree minus one cotangent identification. -/
theorem cotangentConormalHomology_kernel (hs : Sheaf.IsLocallySurjective φ) :
    let ψ := (sheafCompose τ (forget₂ CommRingCat RingCat.{w})).map φ ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} τ).inv.app (ringCatSheaf B)
    let K := cotangentKernelInSourceRing φ
    let η := (SheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 C) ψ).unit.app K
    let L := cotangentCochainComplexOfSheafMap φ
    ∃ e : L.homology (-1) ≅ cotangentKernelInQuotientRing φ,
      ∀ (V : C) (s : K.val.obj (op V)),
        ∃ z : (L.cycles (-1)).val.obj (op V),
          (L.iCycles (-1)).val.app (op V) z =
            cotangentConormalCycleValue φ V
              ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 C) ψ)).val.app (op V) s) ∧
          (L.homologyπ (-1) ≫ e.hom).val.app (op V) z = η.val.app (op V) s := by
  intro ψ K η L
  have : Presheaf.IsLocallySurjective τ φ.hom := hs
  let α := presentationRingHom.{w,w,w} τ φ
  let f := SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 C) ψ
  let k := Stacks.SheafOfModules.kernelIsoKerObj f
  have hk : k.hom ≫ Stacks.SheafOfModules.kerIota f = kernel.ι f :=
    IsLimit.conePointUniqueUpToIso_hom_comp (kernelIsKernel f)
      (Stacks.SheafOfModules.kerIsLimit f) WalkingParallelPair.zero
  let adj := SheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 C) ψ
  obtain ⟨x, hx⟩ := cotangentConormalIsoOfAdjunction adj k
    (conormalModuleHomEquivOf.{w,w,w} τ φ α rfl)
    (conormalModuleHomEquivOf_comp.{w,w,w} τ φ α rfl)
  obtain ⟨e, he⟩ := cotangentConormalHomology_exists φ hs
  refine ⟨e ≪≫ x, ?_⟩
  intro V s
  let a : A.obj.obj (op V) := (kernel.ι f).val.app (op V) s
  let g : (idealSheaf.{w,w,w} τ α).val.obj (op V) := k.hom.val.app (op V) s
  have hg : g.val = a := congrArg (fun p => p.val.app (op V) s) hk
  have ha : φ.hom.app (op V) a = 0 := by
    rw [← hg]
    exact RingHom.mem_ker.mp (coe_mem_kernelIdeal.{w,w,w} τ φ α rfl (op V) g)
  obtain ⟨z, hz, hz'⟩ := he V a ha
  refine ⟨z, hz, ?_⟩
  have h := conormalModuleHomEquivOf_app_conormalClass.{w,w,w} τ φ α rfl A (𝟙 A)
    _ x.hom (op V) g ⟨a, RingHom.mem_ker.mpr ha⟩ hg
  exact (congrArg (fun v => x.hom.val.app (op V) v) hz').trans
    (h.symm.trans (congrArg (fun p => p.val.app (op V) s) hx))

end HodgeAtoms.Stack
