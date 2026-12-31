module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_cover_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_space_hom_of_stack_maps
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import StacksFrontier.AlgebraicGeometry.Groupoids.FiniteFlatQuotient.FieldObjectDivision
import StacksFrontier.AlgebraicGeometry.Quot.ResidueFieldTestScheme
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ClosedPointDegree

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- On the slice of the small étale site of a pseudofunctor from schemes to categories,
over an affine object `U`, for an object `V` whose structure arrow generates a covering
sieve of the terminal object, the restriction map of the commutative-ring-valued structure
sheaf from `U` to `V` induces a surjection on prime spectra. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_cover_sections_faithfully_flat_commring_comap_surjective"]
theorem affineSlice_coverSections_commRing_comap_surjective (X : SchPseudofunctor.{u})
    (U : AlgebraicSpaceEtaleObject X) (hU : IsAffineEtaleObject U)
    (V : Over U)
    (hcov : Sieve.generate (Presieve.singleton (Over.mkIdTerminal.{u + 1, u + 1}.from V)) ∈
      ((etaleTopology X).over U) (Over.mk (𝟙 U))) :
    Function.Surjective
      (PrimeSpectrum.comap ((structureSheafCommRing X).obj.map
        (Over.mkIdTerminal.{u + 1, u + 1}.from V).left.op).hom) := by
  classical
  -- The underlying arrow `V.left ⟶ U` in `X_et` and its presheaf morphism.
  set f : V.left ⟶ U := (Over.mkIdTerminal.{u + 1, u + 1}.from V).left with hf_def
  set φf : V.left.V.obj ⟶ U.V.obj := (EtaleSiteHom.φ f).hom with hφf_def
  -- Step A: the covering hypothesis makes `φf` surjective on points.
  have hpoint : ∀ x : Points U.V.obj, ∃ y : Points V.left.V.obj,
      Points.map φf y = x := by
    -- Every morphism of `X_et` is étale on underlying algebraic spaces (generic `X`).
    have het : ∀ {A B : AlgebraicSpaceEtaleObject X} (g : A ⟶ B),
        IsEtaleSpaceHom (EtaleSiteHom.φ g) := by
      intro A B g
      exact isEtaleSpaceHom_of_stackMaps_repEtale (EtaleSiteHom.φ g) A.v B.v g.iso
        A.isEtale B.isEtale
    -- The slice covering hypothesis, read in `X_et`.
    have hUcov : Sieve.generate (Presieve.singleton f) ∈ (etaleTopology X) U := by
      have h := (GrothendieckTopology.mem_over_iff (J := etaleTopology X) (X := U)
        (Y := Over.mk (𝟙 U))
        (Sieve.generate
          (Presieve.singleton (Over.mkIdTerminal.{u + 1, u + 1}.from V)))).1 hcov
      rw [Sieve.overEquiv_generate] at h
      refine (etaleTopology X).superset_covering ?_ h
      rw [Sieve.generate_le_iff]
      rintro Z g ⟨W, b, a, hb, rfl⟩
      cases hb
      exact ⟨V.left, a, f, Presieve.singleton.mk, rfl⟩
    -- The topology of sieves jointly surjective on points contains the étale topology.
    let pointSurjTop : GrothendieckTopology (AlgebraicSpaceEtaleObject X) :=
      { sieves := fun W => {S | ∀ x : Points W.V.obj,
          ∃ (Z : AlgebraicSpaceEtaleObject X) (g : Z ⟶ W), S g ∧
            ∃ y : Points Z.V.obj, Points.map (EtaleSiteHom.φ g).hom y = x}
        top_mem' := fun W x => ⟨W, 𝟙 W, trivial, x, pointsMap_id _ x⟩
        pullback_stable' := fun W₁ W₂ S h hS x₂ => by
          obtain ⟨Z, g, hgS, y, hy⟩ := hS (Points.map (EtaleSiteHom.φ h).hom x₂)
          obtain ⟨a₂, rfl⟩ := Points.exists_rep x₂
          obtain ⟨b, rfl⟩ := Points.exists_rep y
          rw [Points.map_mk, Points.map_mk] at hy
          obtain ⟨L, hL, i, j, hij⟩ := points_mk_eq_iff.1 hy
          have hnat₁ := NatTrans.naturality_apply (EtaleSiteHom.φ h).hom j.op a₂.x
          have hnat₂ := NatTrans.naturality_apply (EtaleSiteHom.φ g).hom i.op b.x
          have he : (EtaleSiteHom.φ h).hom.app (op L) (W₂.V.obj.map j.op a₂.x) =
              (EtaleSiteHom.φ g).hom.app (op L) (Z.V.obj.map i.op b.x) :=
            hnat₁.trans (hij.symm.trans hnat₂.symm)
          obtain ⟨P, α, β, p, hαβ, hpα, -⟩ :=
            exists_etaleSite_overlap h g (het g) _ _ he
          refine ⟨P, α, ?_, Points.mk ⟨L, hL, p⟩, ?_⟩
          · change S (α ≫ h)
            rw [hαβ]
            exact S.downward_closed hgS β
          · rw [Points.map_mk, hpα]
            exact Points.sound ⟨L, hL, 𝟙 L, j, by simp⟩
        transitive' := fun W S hS R hR x => by
          obtain ⟨Z, g, hg, y, hy⟩ := hS x
          obtain ⟨Y, g₂, hg₂, z, hz⟩ := hR hg y
          refine ⟨Y, g₂ ≫ g, hg₂, z, ?_⟩
          change Points.map ((EtaleSiteHom.φ g₂).hom ≫ (EtaleSiteHom.φ g).hom) z = x
          rw [pointsMap_comp, hz, hy] }
    have hle : etaleTopology X ≤ pointSurjTop := by
      rw [etaleTopology, Precoverage.toGrothendieck_le_iff_le_toPrecoverage]
      intro W R hR x
      obtain ⟨Z, g, hg, y, hy⟩ := hR.2 x
      exact ⟨Z, g, ⟨Z, 𝟙 Z, g, hg, Category.id_comp g⟩, y, hy⟩
    intro x
    obtain ⟨Z, g, hg, y, hy⟩ := hle U hUcov x
    obtain ⟨W', α, β, hβ, hαβ⟩ := hg
    cases hβ
    refine ⟨Points.map (EtaleSiteHom.φ α).hom y, ?_⟩
    have hcomp : Points.map (EtaleSiteHom.φ g).hom y =
        Points.map φf (Points.map (EtaleSiteHom.φ α).hom y) := by
      rw [← hαβ]
      exact pointsMap_comp _ _ y
    rw [← hy, hcomp]
  -- Step B: the structure presheaf is already a sheaf, giving comparison isomorphisms.
  have hcR : Presheaf.IsSheaf (etaleTopology X)
      (structurePresheaf X ⋙ forget₂ CommRingCat RingCat) := by
    apply (Presheaf.isSheaf_iff_isSheaf_forget
      (J := etaleTopology X)
      (P' := structurePresheaf X ⋙ forget₂ CommRingCat RingCat)
      (s := forget RingCat)).2
    rw [CategoryTheory.isSheaf_iff_isSheaf_of_type]
    rw [etaleTopology, Precoverage.isSheaf_toGrothendieck_iff]
    intro V₀ W₀ g R hR
    exact structurePresheaf_etaleCoverDescent X g R hR
  have hc : Presheaf.IsSheaf (etaleTopology X) (structurePresheaf X) :=
    Presheaf.isSheaf_of_isSheaf_comp (etaleTopology X) _
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1}) hcR
  -- Step C: surjectivity for the map on global functions, by field-point evaluation.
  have hcore : Function.Surjective (PrimeSpectrum.comap (globalFunctionsMap φf)) := by
    -- Evaluation of global functions at a field-valued point.
    let ev' : ∀ {F : Scheme.{u}ᵒᵖ ⥤ Type u} (a : FieldPoint F),
        globalFunctions F →+* Γ(a.S, ⊤) := fun {F} a =>
      { toFun := fun s => s.1 (Functor.elementsMk F (op a.S) a.x)
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hcompat : ∀ {F : Scheme.{u}ᵒᵖ ⥤ Type u} (a : FieldPoint F)
        (s : globalFunctions F) {T : Scheme.{u}} (u : T ⟶ a.S),
        (Scheme.Γ.map u.op).hom (ev' a s) =
          s.1 (Functor.elementsMk F (op T) (F.map u.op a.x)) := by
      intro F a s T u
      exact s.2 (⟨u.op, rfl⟩ :
        Functor.elementsMk F (op a.S) a.x ⟶
          Functor.elementsMk F (op T) (F.map u.op a.x))
    -- Restriction of global functions between spectra of fields is injective.
    have hinjΓ : ∀ {S T : Scheme.{u}} (hS : IsSpecOfField S) (hT : IsSpecOfField T)
        (u : T ⟶ S), Function.Injective u.appTop.hom := by
      intro S T hS hT u
      obtain ⟨KS, hKS, ⟨eS⟩⟩ := (IsSpecOfField.iff S).1 hS
      obtain ⟨KT, hKT, ⟨eT⟩⟩ := (IsSpecOfField.iff T).1 hT
      letI : Field KS := hKS.toField
      letI : Field KT := hKT.toField
      have hφ : Function.Injective
          ((Stacks.AlgebraicGeometry.sectionsRingEquivOfIsoSpecField KT eT).toRingHom.comp
            (u.appTop.hom.comp
              (Stacks.AlgebraicGeometry.sectionsRingEquivOfIsoSpecField KS eS).symm.toRingHom)) :=
        RingHom.injective _
      intro x y hxy
      apply (Stacks.AlgebraicGeometry.sectionsRingEquivOfIsoSpecField KS eS).injective
      apply hφ
      have hx : ∀ z : Γ(S, ⊤),
          (Stacks.AlgebraicGeometry.sectionsRingEquivOfIsoSpecField KS eS).symm.toRingHom
            ((Stacks.AlgebraicGeometry.sectionsRingEquivOfIsoSpecField KS eS) z) = z :=
        fun z => RingEquiv.symm_apply_apply _ _
      simp only [RingHom.comp_apply, hx]
      exact congrArg _ hxy
    obtain ⟨A, hA, ⟨eU⟩⟩ := hU
    haveI : IsAffine A := hA
    -- The identification of `Γ(U.V.obj)` with `Γ(A, ⊤)`.
    let pU : U.V.obj ≅ yoneda.obj A :=
      { hom := eU.hom.hom
        inv := eU.inv.hom
        hom_inv_id := congrArg InducedCategory.Hom.hom eU.hom_inv_id
        inv_hom_id := by
          change eU.inv.hom ≫ eU.hom.hom = 𝟙 (AlgSpace.ofScheme.obj A).obj
          exact congrArg InducedCategory.Hom.hom eU.inv_hom_id }
    let σU : globalFunctions U.V.obj ≃+* Γ(A, ⊤) :=
      (RingEquiv.ofRingHom (globalFunctionsMap pU.inv) (globalFunctionsMap pU.hom)
        (by rw [globalFunctionsMap_comp, pU.inv_hom_id, globalFunctionsMap_id])
        (by rw [globalFunctionsMap_comp, pU.hom_inv_id, globalFunctionsMap_id])).trans
        (representedGlobalSectionsEvaluation A)
    have hσ : ∀ s : globalFunctions U.V.obj,
        σU s = s.1 (Functor.elementsMk U.V.obj (op A)
          (eU.inv.hom.app (op A) (𝟙 A))) := by
      intro s
      exact globalFunctionsMap_apply_val pU.inv s
        (Functor.elementsMk (yoneda.obj A) (op A) (𝟙 A))
    intro pΓ
    -- The prime of `Γ(A, ⊤)` corresponding to `pΓ`, its point of `A`, and the field point.
    set pA : PrimeSpectrum Γ(A, ⊤) :=
      PrimeSpectrum.comap σU.symm.toRingHom pΓ with hpA_def
    let xp : A := (isAffineOpen_top (X := A)).fromSpec pA
    have hprime : (isAffineOpen_top (X := A)).primeIdealOf ⟨xp, trivial⟩ = pA := by
      show (isAffineOpen_top (X := A)).isoSpec.hom ⟨xp, trivial⟩ = pA
      have hxpeq : (⟨xp, trivial⟩ : (⊤ : A.Opens).toScheme) =
          (isAffineOpen_top (X := A)).isoSpec.inv pA := rfl
      rw [hxpeq]
      have h := (Scheme.Hom.comp_apply (isAffineOpen_top (X := A)).isoSpec.inv
        (isAffineOpen_top (X := A)).isoSpec.hom pA).symm
      rw [Iso.inv_hom_id] at h
      exact h
    let t0 : Spec (A.residueField xp) ⟶ A := A.fromSpecResidueField xp
    let aU : FieldPoint U.V.obj :=
      ⟨Spec (A.residueField xp),
        IsSpecOfField.ofSpec _ (Field.toIsField _),
        eU.inv.hom.app (op (Spec (A.residueField xp))) t0⟩
    -- Evaluation at `aU` is evaluation at `xp` composed with `σU`.
    have hγ : Stacks.AlgebraicGeometry.sectionsRingEquivOfIsoSpecField (↥(A.residueField xp)) (Iso.refl _) =
        (Scheme.ΓSpecIso (CommRingCat.of ↥(A.residueField xp))).commRingCatIsoToRingEquiv := by
      ext z
      simp only [Stacks.AlgebraicGeometry.sectionsRingEquivOfIsoSpecField, CategoryTheory.Functor.mapIso_refl,
        CategoryTheory.Iso.op_refl]
      simp
      rfl
    have hev : ∀ z : Γ(A, ⊤),
        (Scheme.ΓSpecIso (A.residueField xp)).hom.hom
            ((A.fromSpecResidueField xp).appTop.hom z) =
          (A.evaluation ⊤ xp trivial).hom z := by
      intro z
      exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom
        ((Stacks.AlgebraicGeometry.Scheme.fromSpecResidueField_appTop_ΓSpecIso_hom A) xp)) z
    have heva : ∀ s : globalFunctions U.V.obj,
        Stacks.AlgebraicGeometry.sectionsRingEquivOfIsoSpecField (↥(A.residueField xp)) (Iso.refl _) (ev' aU s) =
          (A.evaluation ⊤ xp trivial).hom (σU s) := by
      intro s
      have hmap : U.V.obj.map t0.op (eU.inv.hom.app (op A) (𝟙 A)) = aU.x := by
        have hnat := NatTrans.naturality_apply eU.inv.hom t0.op (𝟙 A)
        rw [← hnat]
        congr 1
      have h1 : ev' aU s = (Scheme.Γ.map t0.op).hom (σU s) := by
        rw [hσ s]
        exact (s.2 (⟨t0.op, hmap⟩ :
          Functor.elementsMk U.V.obj (op A) (eU.inv.hom.app (op A) (𝟙 A)) ⟶
            Functor.elementsMk U.V.obj (op (Spec (A.residueField xp))) aU.x)).symm
      rw [hγ, h1]
      exact hev (σU s)
    obtain ⟨y, hy⟩ := hpoint (Points.mk aU)
    obtain ⟨b, hb⟩ := Points.exists_rep y
    let b' : FieldPoint U.V.obj := ⟨b.S, b.isSpecOfField, φf.app _ b.x⟩
    have hmk : Points.mk b' = Points.mk aU := by
      have h := hy
      rw [← hb, Points.map_mk] at h
      exact h
    obtain ⟨L, hL, i, j, hij⟩ := points_mk_eq_iff.1 hmk
    -- Vanishing at the two points of `U` related over `L` agrees.
    have key : ∀ s : globalFunctions U.V.obj, ev' b' s = 0 ↔ ev' aU s = 0 := by
      intro s
      have hL1 := hcompat b' s i
      have hL2 := hcompat aU s j
      rw [hij] at hL1
      have heq : i.appTop.hom (ev' b' s) =
          j.appTop.hom (ev' aU s) := hL1.trans hL2.symm
      constructor
      · intro h
        apply hinjΓ aU.isSpecOfField hL j
        rw [← heq, h]
        simp
      · intro h
        apply hinjΓ b'.isSpecOfField hL i
        rw [heq, h]
        simp
    obtain ⟨Kb, hKb, ⟨eb⟩⟩ := (IsSpecOfField.iff b.S).1 b.isSpecOfField
    letI : Field Kb := hKb.toField
    let evb : globalFunctions V.left.V.obj →+* Kb :=
      (Stacks.AlgebraicGeometry.sectionsRingEquivOfIsoSpecField Kb eb).toRingHom.comp (ev' b)
    have hkerprime : (RingHom.ker evb).IsPrime := by
      refine ⟨?_, ?_⟩
      · intro htop
        have hmem : (1 : globalFunctions V.left.V.obj) ∈ RingHom.ker evb := by
          rw [htop]
          exact trivial
        have h1 : evb (1 : globalFunctions V.left.V.obj) = 0 :=
          RingHom.mem_ker.1 hmem
        rw [map_one] at h1
        exact one_ne_zero h1
      · intro x y hxy
        simp only [RingHom.mem_ker, map_mul] at hxy
        rcases mul_eq_zero.1 hxy with h | h
        · exact Or.inl (RingHom.mem_ker.2 h)
        · exact Or.inr (RingHom.mem_ker.2 h)
    refine ⟨⟨RingHom.ker evb, hkerprime⟩, ?_⟩
    rw [PrimeSpectrum.ext_iff]
    apply Ideal.ext
    intro s
    have hevb : evb (globalFunctionsMap φf s) =
        Stacks.AlgebraicGeometry.sectionsRingEquivOfIsoSpecField Kb eb (ev' b' s) := by
      have h2 : ev' b (globalFunctionsMap φf s) = ev' b' s :=
        globalFunctionsMap_apply_val φf s
          (Functor.elementsMk V.left.V.obj (op b.S) b.x)
      show (Stacks.AlgebraicGeometry.sectionsRingEquivOfIsoSpecField Kb eb).toRingHom
          (ev' b (globalFunctionsMap φf s)) = _
      rw [h2]
      rfl
    simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, RingHom.mem_ker]
    rw [hevb, RingEquiv.map_eq_zero_iff, key s]
    have hva : ev' aU s = 0 ↔ (A.evaluation ⊤ xp trivial).hom (σU s) = 0 := by
      rw [← RingEquiv.map_eq_zero_iff
        (Stacks.AlgebraicGeometry.sectionsRingEquivOfIsoSpecField (↥(A.residueField xp)) (Iso.refl _)), heva s]
    rw [hva]
    have hsymm : ∀ z : globalFunctions U.V.obj,
        σU.symm.toRingHom (σU z) = z :=
      fun z => RingEquiv.symm_apply_apply _ _
    constructor
    · intro h
      have hmem : σU s ∈ RingHom.ker (A.evaluation ⊤ xp trivial).hom :=
        RingHom.mem_ker.2 h
      rw [Stacks.EtaleCohomology.ker_evaluation (isAffineOpen_top (X := A)) xp trivial,
        hprime] at hmem
      simpa only [hpA_def, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, hsymm] using hmem
    · intro h
      have hmem : σU s ∈ pA.asIdeal := by
        simpa only [hpA_def, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, hsymm] using h
      rw [← hprime,
        ← Stacks.EtaleCohomology.ker_evaluation (isAffineOpen_top (X := A)) xp trivial] at hmem
      exact RingHom.mem_ker.1 hmem
  -- Transport the surjectivity from global functions to the structure sheaf along
  -- the sheafification isomorphism `ic` (the unit is an isomorphism since `hc`).
  let ic := CategoryTheory.isoSheafify (etaleTopology X) hc
  let eU : globalFunctions U.V.obj ≃+*
      ((structureSheafCommRing X).obj.obj (op U)) :=
    (ic.app (op U)).commRingCatIsoToRingEquiv
  let eV : globalFunctions V.left.V.obj ≃+*
      ((structureSheafCommRing X).obj.obj (op V.left)) :=
    (ic.app (op V.left)).commRingCatIsoToRingEquiv
  have hψ : ((structureSheafCommRing X).obj.map f.op).hom.comp eU.toRingHom =
      eV.toRingHom.comp (globalFunctionsMap φf) := by
    have h := congrArg CommRingCat.Hom.hom (ic.hom.naturality f.op)
    rw [CommRingCat.hom_comp, CommRingCat.hom_comp] at h
    exact h.symm
  have hψ2 : ((structureSheafCommRing X).obj.map f.op).hom =
      eV.toRingHom.comp ((globalFunctionsMap φf).comp eU.symm.toRingHom) := by
    have step1 : ((structureSheafCommRing X).obj.map f.op).hom =
        (((structureSheafCommRing X).obj.map f.op).hom.comp eU.toRingHom).comp
          eU.symm.toRingHom := by
      ext a
      simp only [RingHom.comp_apply, RingHom.id_apply]
      congr 1
      exact (RingEquiv.apply_symm_apply eU a).symm
    calc ((structureSheafCommRing X).obj.map f.op).hom
        = (((structureSheafCommRing X).obj.map f.op).hom.comp eU.toRingHom).comp
            eU.symm.toRingHom := step1
      _ = (eV.toRingHom.comp (globalFunctionsMap φf)).comp eU.symm.toRingHom := by
            rw [hψ]
      _ = eV.toRingHom.comp ((globalFunctionsMap φf).comp eU.symm.toRingHom) :=
            RingHom.comp_assoc _ _ _
  intro p
  obtain ⟨qΓ, hq⟩ := hcore (PrimeSpectrum.comap eU.toRingHom p)
  refine ⟨PrimeSpectrum.comap eV.symm.toRingHom qΓ, ?_⟩
  have hidV : ∀ x : PrimeSpectrum (globalFunctions V.left.V.obj),
      PrimeSpectrum.comap eV.toRingHom
          (PrimeSpectrum.comap eV.symm.toRingHom x) = x := by
    intro x
    have hcomp : eV.symm.toRingHom.comp eV.toRingHom = RingHom.id _ := by
      apply RingHom.ext
      intro a
      simp only [RingHom.comp_apply, RingHom.id_apply]
      exact RingEquiv.symm_apply_apply eV a
    calc PrimeSpectrum.comap eV.toRingHom (PrimeSpectrum.comap eV.symm.toRingHom x)
        = PrimeSpectrum.comap (eV.symm.toRingHom.comp eV.toRingHom) x := by
          simp only [PrimeSpectrum.comap_comp, Function.comp_apply]
      _ = x := by
          rw [hcomp, PrimeSpectrum.comap_id]
  calc PrimeSpectrum.comap ((structureSheafCommRing X).obj.map f.op).hom
        (PrimeSpectrum.comap eV.symm.toRingHom qΓ)
      = PrimeSpectrum.comap eU.symm.toRingHom
          (PrimeSpectrum.comap (globalFunctionsMap φf) qΓ) := by
        rw [hψ2]
        simp only [PrimeSpectrum.comap_comp, Function.comp_assoc, Function.comp_apply, hidV]
    _ = p := by
        rw [hq]
        have hcomp : eU.toRingHom.comp eU.symm.toRingHom = RingHom.id _ := by
          ext a
          simp only [RingHom.comp_apply, RingHom.id_apply]
          exact RingEquiv.apply_symm_apply eU a
        calc PrimeSpectrum.comap eU.symm.toRingHom (PrimeSpectrum.comap eU.toRingHom p)
            = PrimeSpectrum.comap (eU.toRingHom.comp eU.symm.toRingHom) p := by
              simp only [PrimeSpectrum.comap_comp, Function.comp_apply]
          _ = p := by
              rw [hcomp, PrimeSpectrum.comap_id]

end HodgeAtoms.Stack
