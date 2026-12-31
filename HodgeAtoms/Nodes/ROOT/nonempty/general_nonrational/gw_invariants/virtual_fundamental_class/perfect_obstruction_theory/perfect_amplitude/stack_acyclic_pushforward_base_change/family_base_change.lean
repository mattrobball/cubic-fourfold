module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.space_rep_transport_first_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_pullback_projection_space_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.chart_fibre_vanishing
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "ℂₛ" => Spec (CommRingCat.of ℂ)
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
set_option quotPrecheck false in
local notation "DerEt[" X "]" => DerivedCategory.{1} (ModEt[X])
set_option quotPrecheck false in
local notation "single₀[" X "]" => DerivedCategory.singleFunctor (ModEt[X]) 0

/-- The source of the family pulled back along `g : B.X ⟶ M.X`: the 2-fibre product of the
family and `g`, viewed as a stack over the base. -/
abbrev pulledSource {C M B : StackOver ℂₛ} (π : StackOver.Hom C M)
    (g : StackInGroupoids.Hom B.X M.X) : StackOver ℂₛ where
  X := twoFibreProductStack π.left g
  toBase := (TauCeti.Stack.twoFiberProduct.snd.{1, 0} π.left g).vcomp B.toBase

/-- The pulled-back family as a morphism of stacks over the base: its underlying morphism is the
second projection of the 2-fibre product. -/
noncomputable def pulledFamily {C M B : StackOver ℂₛ} (π : StackOver.Hom C M)
    (g : StackInGroupoids.Hom B.X M.X) : StackOver.Hom (pulledSource π g) B :=
  StackOver.Hom.mk' (TauCeti.Stack.twoFiberProduct.snd.{1, 0} π.left g) (by
    intro T x
    rfl)

/-- The underlying morphism of the pulled-back family is the second projection of the 2-fibre
product. -/
@[simp] theorem pulledFamily_left {C M B : StackOver ℂₛ} (π : StackOver.Hom C M)
    (g : StackInGroupoids.Hom B.X M.X) :
    (pulledFamily π g).left = TauCeti.Stack.twoFiberProduct.snd.{1, 0} π.left g :=
  StackOver.Hom.toStrongTrans_mk' _ _

/-- Properness passes to the pulled-back family: a representation of `(snd, v)` over a test
scheme has the same representing space and projection as the corresponding representation of
`(π, v ∘ g)`. -/
theorem isProperStack_pulledFamily {C M B : StackOver ℂₛ} (π : StackOver.Hom C M)
    (g : StackInGroupoids.Hom B.X M.X)
    (hProper : IsProperStack π.left) :
    IsProperStack (pulledFamily π g).left := by
  rw [pulledFamily_left]
  rw [IsProperStack.iff_representable] at hProper ⊢
  refine ⟨(twoFibreProductStack π.left g).isGroupoid, B.X.isGroupoid, fun V v => ?_⟩
  obtain ⟨R, hR⟩ := hProper.2.2 V (v.vcomp g)
  obtain ⟨R', hR'⟩ := dmPullbackProjectionSpaceRep π.left g v R
  exact ⟨R', (congrArg
    (fun a : Σ F : SchemePresheaf.{0}, F ⟶ yoneda.obj V => IsProperHom a.2) hR').mpr hR⟩

/-- Flatness and local finite presentation pass to the pulled-back family, by the same
transport of representations as for properness. -/
theorem isRepresentableWith_pulledFamily {C M B : StackOver ℂₛ} (π : StackOver.Hom C M)
    (g : StackInGroupoids.Hom B.X M.X)
    (hFlatFP : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) π.left) :
    IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation))
      (pulledFamily π g).left := by
  rw [pulledFamily_left]
  refine ⟨(twoFibreProductStack π.left g).isGroupoid, B.X.isGroupoid, fun V v => ?_⟩
  obtain ⟨R, hR⟩ := hFlatFP.2.2 V (v.vcomp g)
  obtain ⟨R', hR'⟩ := dmPullbackProjectionSpaceRep π.left g v R
  exact ⟨R', (congrArg
    (fun a : Σ F : SchemePresheaf.{0}, F ⟶ yoneda.obj V =>
      HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) a.2) hR').mpr hR⟩

/-- The fibre hypothesis passes to the pulled-back family: applying the original fibre
hypothesis to `s ∘ g` gives a representation whose representing space and base map are those of
the representation of the pulled-back family. -/
theorem pulledFamily_fibre {C M B : StackOver ℂₛ} (π : StackOver.Hom C M)
    (g : StackInGroupoids.Hom B.X M.X)
    (hFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X),
      ∃ (R : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf))) :
    ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) B.X),
      ∃ (R : SpaceRep (pulledFamily π g).left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf)) := by
  intro k _ _ s
  obtain ⟨R, D, d, e, he, hd, hdim, h1⟩ := hFibre k (s.vcomp g)
  obtain ⟨R', hR'⟩ := dmPullbackProjectionSpaceRep π.left g s R
  obtain ⟨hspace, hheq⟩ := Sigma.mk.inj hR'
  let e' : R'.space ≅ yoneda.obj D := eqToIso hspace ≪≫ e
  have he' : e'.hom ≫ yoneda.map d = R'.toBase := by
    have hleft : HEq (eqToHom hspace ≫ R.toBase) R.toBase :=
      eqToHom_comp_heq R.toBase hspace
    have hbase : eqToHom hspace ≫ R.toBase = R'.toBase :=
      eq_of_heq (hleft.trans hheq.symm)
    calc e'.hom ≫ yoneda.map d
        = (eqToHom hspace ≫ e.hom) ≫ yoneda.map d := by
          simp [e', eqToIso.hom]
      _ = eqToHom hspace ≫ (e.hom ≫ yoneda.map d) := by rw [Category.assoc]
      _ = eqToHom hspace ≫ R.toBase := by rw [he]
      _ = R'.toBase := hbase
  rw [pulledFamily_left]
  exact ⟨R', D, d, e', he', hd, hdim, h1⟩

/-- The pullback of a finite locally free module to the pulled-back family is finite locally
free. -/
theorem pulledFamily_pullback_finite {C M B : StackOver ℂₛ} (π : StackOver.Hom C M)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X) (hB : IsDeligneMumford B.X)
    (F : ModEt[C.X]) (hF : SheafOfModules.isFiniteLocallyFree (Oet[C.X]) F)
    (g : StackInGroupoids.Hom B.X M.X) :
    SheafOfModules.isFiniteLocallyFree (Oet[(pulledSource π g).X])
      ((Sheaf.modulePullback (RingEt[C.X]) (RingEt[(pulledSource π g).X])
        (inducedEtaleRingedToposMorphism
          (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left g) hC
          (dmStackFibreProduct_isDeligneMumford π.left g hC hM hB))).obj F) := by
  exact chartModulePullbackFiniteLocallyFree (RingEt[C.X]) (RingEt[(pulledSource π g).X])
    (inducedEtaleRingedToposMorphism
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left g) hC
      (dmStackFibreProduct_isDeligneMumford π.left g hC hM hB)) hF

/-- The pulled-back family is fibre acyclic for a pulled-back module as soon as the original family
has the required models on the representations of its fibres over points that factor through the
base change. -/
@[blueprint "HodgeAtoms.Stack.stackFibreAcyclic_pulledFamily_of_fibres"]
theorem stackFibreAcyclic_pulledFamily_of_fibres {C M B : StackOver ℂₛ} (π : StackOver.Hom C M)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X) (hB : IsDeligneMumford B.X)
    (F : ModEt[C.X])
    (g : StackInGroupoids.Hom B.X M.X)
    (hFV : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) B.X)
      (R : SpaceRep π.left (s.vcomp g)) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
      (e : R.space ≅ yoneda.obj D),
      e.hom ≫ yoneda.map d = R.toBase → IsProper d → topologicalKrullDim D ≤ 1 →
      IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf)) →
      ∃ N : D.Modules, Scheme.Modules.isFiniteLocallyFree D N ∧
        Nonempty ((Sheaf.modulePullback (zariskiLiftedCommRingSheaf.{0, 1} D).1
            (RingEt[schemeStack D]) (etaleZariskiRingedToposMorphism D)).obj
              ((nativeZariskiModuleLift D).obj N) ≅
          (Sheaf.modulePullback (RingEt[C.X]) (RingEt[schemeStack D])
            (inducedEtaleRingedToposMorphism
              ((HodgeAtoms.Stack.ofPresheafHom e.symm.hom :
                  (schemeStack D).toSchPseudofunctor ⟶
                    CategoryTheory.Pseudofunctor.ofPresheaf.{1} R.space) ≫
                R.bicategoricalEquivalence.hom ≫
                TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left (s.vcomp g))
              hC (schemeStack_isDeligneMumford D))).obj F) ∧
        ∀ i : ℕ, 1 ≤ i → Subsingleton (Scheme.Modules.Cohomology N i)) :
    StackFibreAcyclic (pulledFamily π g)
      (dmStackFibreProduct_isDeligneMumford π.left g hC hM hB) hB
      ((Sheaf.modulePullback (RingEt[C.X]) (RingEt[(pulledSource π g).X])
        (inducedEtaleRingedToposMorphism
          (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left g) hC
          (dmStackFibreProduct_isDeligneMumford π.left g hC hM hB))).obj F) := by
  classical
  let hPulled : IsDeligneMumford (pulledSource π g).X :=
    dmStackFibreProduct_isDeligneMumford π.left g hC hM hB
  let r : StackInGroupoids.Hom (pulledSource π g).X C.X :=
    TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left g
  let F' : ModEt[(pulledSource π g).X] :=
    (Sheaf.modulePullback (RingEt[C.X]) (RingEt[(pulledSource π g).X])
      (inducedEtaleRingedToposMorphism r hC hPulled)).obj F
  change StackFibreAcyclic (pulledFamily π g) hPulled hB F'
  rw [stackFibreAcyclic_iff]
  rw [pulledFamily_left]
  intro k _ _ s R' D d e he hd hdim h1
  obtain ⟨Rout, eH, hsigma, hbase, ⟨hproj⟩⟩ :=
    exists_spaceRep_transport_first_projection (f := π.left) (g := g) (v := s) R'
  let eRout : Rout.space ≅ yoneda.obj D := eH ≪≫ e
  have heRout : eRout.hom ≫ yoneda.map d = Rout.toBase := by
    have hcomp : eRout.hom = eH.hom ≫ e.hom := rfl
    rw [hcomp, Category.assoc, he, hbase]
  let hD : IsDeligneMumford (schemeStack D) := schemeStack_isDeligneMumford D
  let ι : StackInGroupoids.Hom (schemeStack D) C.X :=
    (HodgeAtoms.Stack.ofPresheafHom eRout.symm.hom :
        (schemeStack D).toSchPseudofunctor ⟶
          CategoryTheory.Pseudofunctor.ofPresheaf.{1} Rout.space) ≫
      Rout.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left (s.vcomp g)
  obtain ⟨N, hNfin, ⟨eN⟩, hNvan⟩ := hFV k s Rout D d eRout heRout hd hdim h1
  let ιF : StackInGroupoids.Hom (schemeStack D) (pulledSource π g).X :=
    (HodgeAtoms.Stack.ofPresheafHom e.symm.hom :
        (schemeStack D).toSchPseudofunctor ⟶
          CategoryTheory.Pseudofunctor.ofPresheaf.{1} R'.space) ≫
      R'.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{1, 0}
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0} π.left g) s
  let lamR : (schemeStack D).toSchPseudofunctor ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{1} Rout.space :=
    HodgeAtoms.Stack.ofPresheafHom eRout.symm.hom
  let lamIn : (schemeStack D).toSchPseudofunctor ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{1} R'.space :=
    HodgeAtoms.Stack.ofPresheafHom e.symm.hom
  let Rest : CategoryTheory.Pseudofunctor.ofPresheaf.{1} R'.space ⟶
      C.X.toSchPseudofunctor :=
    R'.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{1, 0}
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} π.left g) s ≫
      TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left g
  let Φ : CategoryTheory.Pseudofunctor.ofPresheaf.{1} Rout.space ⟶
      C.X.toSchPseudofunctor :=
    Rout.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left (s.vcomp g)
  let H : CategoryTheory.Pseudofunctor.ofPresheaf.{1} Rout.space ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{1} R'.space :=
    HodgeAtoms.Stack.ofPresheafHom eH.hom
  let Es : CategoryTheory.Pseudofunctor.ofPresheaf.{1} R'.space ⟶
      CategoryTheory.Pseudofunctor.ofPresheaf.{1} Rout.space :=
    HodgeAtoms.Stack.ofPresheafHom eH.symm.hom
  have heRout_symm : eRout.symm.hom = e.symm.hom ≫ eH.symm.hom := by
    simp [eRout, Iso.symm_hom]
  let compIso1 : @Iso _ (CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack D).toSchPseudofunctor)
      (G := CategoryTheory.Pseudofunctor.ofPresheaf.{1} Rout.space)) lamR (lamIn ≫ Es) :=
    eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom heRout_symm) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp e.symm.hom eH.symm.hom
  have hcancel : eH.symm.hom ≫ eH.hom = 𝟙 R'.space :=
    eH.inv_hom_id
  let lamIn_id : @Iso _ (CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      (F := CategoryTheory.Pseudofunctor.ofPresheaf.{1} R'.space)
      (G := CategoryTheory.Pseudofunctor.ofPresheaf.{1} R'.space))
      (Es ≫ H) (𝟙 (CategoryTheory.Pseudofunctor.ofPresheaf.{1} R'.space)) :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp eH.symm.hom eH.hom).symm ≪≫
      eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom hcancel) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapId R'.space
  let hcell : @Iso _ (CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack D).toSchPseudofunctor)
      (G := C.X.toSchPseudofunctor)) ι (lamIn ≫ Rest) :=
    Bicategory.whiskerLeftIso lamR hproj ≪≫
      Bicategory.whiskerRightIso compIso1 (H ≫ Rest) ≪≫
      Bicategory.associator lamIn Es (H ≫ Rest) ≪≫
      Bicategory.whiskerLeftIso lamIn (Bicategory.associator Es H Rest).symm ≪≫
      (Bicategory.associator lamIn (Es ≫ H) Rest).symm ≪≫
      Bicategory.whiskerRightIso (Bicategory.whiskerLeftIso lamIn lamIn_id) Rest ≪≫
      Bicategory.whiskerRightIso (Bicategory.rightUnitor lamIn) Rest
  let assocIso : @Iso _ (CategoryTheory.Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack D).toSchPseudofunctor)
      (G := C.X.toSchPseudofunctor)) (lamIn ≫ Rest) (ιF.vcomp r) :=
    Bicategory.whiskerLeftIso lamIn
        (Bicategory.associator R'.bicategoricalEquivalence.hom
          (TauCeti.Stack.twoFiberProduct.fst.{1, 0}
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0} π.left g) s)
          (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left g)).symm ≪≫
      (Bicategory.associator lamIn
        (R'.bicategoricalEquivalence.hom ≫
          TauCeti.Stack.twoFiberProduct.fst.{1, 0}
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0} π.left g) s)
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left g)).symm
  refine ⟨N, hNfin, ⟨eN ≪≫
    (HodgeAtoms.etaleModuleTwoIso hcell hC hD).app F ≪≫
    (HodgeAtoms.etaleModuleTwoIso assocIso hC hD).app F ≪≫
    (HodgeAtoms.etaleModuleCompIso r ιF hC hPulled hD).app F⟩, hNvan⟩

/-- Fibre acyclicity passes to the pulled-back family. -/
theorem stackFibreAcyclic_pulledFamily {C M B : StackOver ℂₛ} (π : StackOver.Hom C M)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X) (hB : IsDeligneMumford B.X)
    (F : ModEt[C.X]) (_hF : SheafOfModules.isFiniteLocallyFree (Oet[C.X]) F)
    (hFV : StackFibreAcyclic π hC hM F)
    (g : StackInGroupoids.Hom B.X M.X) :
    StackFibreAcyclic (pulledFamily π g)
      (dmStackFibreProduct_isDeligneMumford π.left g hC hM hB) hB
      ((Sheaf.modulePullback (RingEt[C.X]) (RingEt[(pulledSource π g).X])
        (inducedEtaleRingedToposMorphism
          (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left g) hC
          (dmStackFibreProduct_isDeligneMumford π.left g hC hM hB))).obj F) :=
  stackFibreAcyclic_pulledFamily_of_fibres π hC hM hB F g fun k _ _ s R D d e he hd hdim h1 =>
    (stackFibreAcyclic_iff π hC hM F).mp hFV k (s.vcomp g) R D d e he hd hdim h1

end HodgeAtoms.Stack
