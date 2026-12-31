module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.coherent_scalar_picard_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_extension_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_chosen_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.scalar_chosen_data.api
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.module_scalar_data.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_restriction_coherence_monoidal
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api.pullback_id_iso_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor.api.pullback_comp_iso_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.IsEquivalence_of_app_isEquivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_restriction_laws
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_ring_laws
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.slice_restriction_strong_monoidal
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.sliceContractedSymmetric
public import StacksFrontier.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete

public noncomputable section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

section ScalarDiagramProbe

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  (O : Sheaf J RingCat.{w})

variable (d : Arrow (SheafOfModules.{w} O))

abbrev Q (U : C) := sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d.hom) U
abbrev R {U V : C} (f : V ⟶ U) :=
  QuotientObject.pullbackFunctor J _ _ ((SheafOfModules.toSheaf O).map d.hom) f
abbrev S (U : C) (s : O.obj.obj (op U)) := moduleScalar d.hom U s


abbrev μcan (U : C) :
    letI := sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d.hom) U
    ∀ (x y : Q J O d U) (W : Over U),
      x.torsor.sheaf.obj.obj (op W) → y.torsor.sheaf.obj.obj (op W) →
        (x ⊗ y).torsor.sheaf.obj.obj (op W) :=
  letI := sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d.hom) U
  fun x y W p q => sliceContractedSection J _ _ ((SheafOfModules.toSheaf O).map d.hom) U x y W p q

def ecan (U : C) :
    letI := sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d.hom) U
    QuotientObject.Trivialization J ((SheafOfModules.toSheaf O).obj d.left)
      ((SheafOfModules.toSheaf O).obj d.right) ((SheafOfModules.toSheaf O).map d.hom) U
      (𝟙_ (Q J O d U)) 0 := by
  letI := sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d.hom) U
  have hspec := (contractedProductSliceLaws J ((SheafOfModules.toSheaf O).obj d.left)
    ((SheafOfModules.toSheaf O).obj d.right) ((SheafOfModules.toSheaf O).map d.hom) U).1
  exact Classical.choose hspec.2.2.2.1

theorem ecan_unique (U : C) :
    letI := sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d.hom) U
    ∀ (e' : QuotientObject.Trivialization J ((SheafOfModules.toSheaf O).obj d.left)
        ((SheafOfModules.toSheaf O).obj d.right) ((SheafOfModules.toSheaf O).map d.hom) U
        (𝟙_ (Q J O d U)) 0),
      (∀ (x : Q J O d U) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
        (λ_ x).hom.toIso.hom.hom.hom.app (op W)
            (μcan J O d U _ x W (e'.iso.hom.hom.hom.app (op W)
              (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
                (op W) (Multiplicative.ofAdd 0))) p) = p) →
      e' = ecan J O d U := by
  letI := sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d.hom) U
  intro e' h'
  have hcan : ∀ (x : Q J O d U) (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)),
      (λ_ x).hom.toIso.hom.hom.hom.app (op W)
          (μcan J O d U _ x W ((ecan J O d U).iso.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
              (op W) (Multiplicative.ofAdd 0))) p) = p :=
    fun x W p => (Classical.choose_spec (contractedProductSliceLaws J
      ((SheafOfModules.toSheaf O).obj d.left) ((SheafOfModules.toSheaf O).obj d.right)
      ((SheafOfModules.toSheaf O).map d.hom) U).1.2.2.2.1 x W p).1
  have key : ∀ (W : Over U),
      e'.iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
            (op W) (Multiplicative.ofAdd 0)) =
        (ecan J O d U).iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
            (op W) (Multiplicative.ofAdd 0)) := by
    intro W
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj (((SheafOfModules.toSheaf O).obj d.left).over U)).obj.obj (op W))
      ((ecan J O d U).iso.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
          (op W) (Multiplicative.ofAdd 0)))
      (e'.iso.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
          (op W) (Multiplicative.ofAdd 0)))
    have hlam := h' (𝟙_ (Q J O d U)) W
      ((ecan J O d U).iso.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
          (op W) (Multiplicative.ofAdd 0)))
    rw [← ha] at hlam
    obtain ⟨a0, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U) (op W)).surjective a
    obtain ⟨a1, rfl⟩ := Multiplicative.ofAdd.surjective a0
    have hbal : μcan J O d U _ _ W
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
              (op W) (Multiplicative.ofAdd a1) •
            (ecan J O d U).iso.hom.hom.hom.app (op W)
              (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
                (op W) (Multiplicative.ofAdd 0)))
          ((ecan J O d U).iso.hom.hom.hom.app (op W)
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
              (op W) (Multiplicative.ofAdd 0))) =
        abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
            (op W) (Multiplicative.ofAdd a1) •
          μcan J O d U _ _ W
            ((ecan J O d U).iso.hom.hom.hom.app (op W)
              (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
                (op W) (Multiplicative.ofAdd 0)))
            ((ecan J O d U).iso.hom.hom.hom.app (op W)
              (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
                (op W) (Multiplicative.ofAdd 0))) :=
      ((contractedProductSliceLaws J ((SheafOfModules.toSheaf O).obj d.left)
        ((SheafOfModules.toSheaf O).obj d.right) ((SheafOfModules.toSheaf O).map d.hom) U).1.2.1
          _ _ W a1 _ _).1
    rw [hbal, (λ_ (𝟙_ (Q J O d U))).hom.toIso.hom.map_smul, hcan] at hlam
    have h1 : abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
          (op W) (Multiplicative.ofAdd a1) =
        abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
          (op W) (Multiplicative.ofAdd 0) := by
      apply Sheaf.Torsor.smul_left_injective (𝟙_ (Q J O d U)).torsor
        ((ecan J O d U).iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
            (op W) (Multiplicative.ofAdd 0)))
      show _ • _ = _ • _
      rw [ofAdd_zero, map_one, one_smul]
      exact hlam
    have ha1 : a1 = 0 := by
      have h2 := (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U) (op W)).injective h1
      have h3 := congrArg Multiplicative.toAdd h2
      rw [toAdd_ofAdd, toAdd_ofAdd] at h3
      exact h3
    rw [← ha, ha1, ofAdd_zero, map_one, one_smul]
  have hiso : e'.iso = (ecan J O d U).iso := by
    apply Iso.ext
    apply Sheaf.Torsor.hom_ext
    ext X c
    obtain ⟨a0, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U) X).surjective c
    obtain ⟨a1, rfl⟩ := Multiplicative.ofAdd.surjective a0
    have hc : abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
          X (Multiplicative.ofAdd a1) •
        abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
          X (Multiplicative.ofAdd 0) =
        abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
          X (Multiplicative.ofAdd a1) := by
      have h0 : abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
            X (Multiplicative.ofAdd 0) = 1 := by
        simp only [ofAdd_zero, map_one]
      rw [h0]
      exact mul_one _
    have hk := key X.unop
    rw [Opposite.op_unop] at hk
    have h1 := e'.iso.hom.map_smul X
      (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
        X (Multiplicative.ofAdd a1))
      (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
        X (Multiplicative.ofAdd 0))
    have h2 := (ecan J O d U).iso.hom.map_smul X
      (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
        X (Multiplicative.ofAdd a1))
      (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
        X (Multiplicative.ofAdd 0))
    rw [← hc]
    exact h1.trans ((congrArg (fun r => abelianSheafToGrpSheafObjEquiv
      (((SheafOfModules.toSheaf O).obj d.left).over U) X (Multiplicative.ofAdd a1) • r) hk).trans
      h2.symm)
  obtain ⟨i, h⟩ := e'
  have hi : i = (ecan J O d U).iso := hiso
  subst hi
  rfl

def restrMon {U V : C} (g : V ⟶ U) :
    letI := sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d.hom) U
    letI := sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d.hom) V
    (R J O d g).Monoidal := by
  letI := sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d.hom) U
  letI := sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d.hom) V
  exact Classical.choose (sliceRestrictionStrongMonoidal_of_laws J _ _
    ((SheafOfModules.toSheaf O).map d.hom) g
    (sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d.hom) U)
    (sliceContractedSymmetric J _ _ ((SheafOfModules.toSheaf O).map d.hom) U)
    (μcan J O d U)
    (contractedProductSliceLaws J _ _ ((SheafOfModules.toSheaf O).map d.hom) U)
    (sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d.hom) V)
    (sliceContractedSymmetric J _ _ ((SheafOfModules.toSheaf O).map d.hom) V)
    (μcan J O d V)
    (contractedProductSliceLaws J _ _ ((SheafOfModules.toSheaf O).map d.hom) V))

theorem restrMon_section {U V : C} (g : V ⟶ U)
    (x y : Q J O d U) (W : Over V)
    (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
    (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))) :
    letI := sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d.hom) U
    letI := sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d.hom) V
    letI := restrMon J O d g
    (Functor.LaxMonoidal.μ (R J O d g) x y).toIso.hom.hom.hom.app (op W)
      (μcan J O d V ((R J O d g).obj x) ((R J O d g).obj y) W p q) =
    μcan J O d U x y ((Over.map g).obj W) p q := by
  letI := sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d.hom) U
  letI := sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d.hom) V
  exact Classical.choose_spec (sliceRestrictionStrongMonoidal_of_laws J _ _
    ((SheafOfModules.toSheaf O).map d.hom) g
    (sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d.hom) U)
    (sliceContractedSymmetric J _ _ ((SheafOfModules.toSheaf O).map d.hom) U)
    (μcan J O d U)
    (contractedProductSliceLaws J _ _ ((SheafOfModules.toSheaf O).map d.hom) U)
    (sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d.hom) V)
    (sliceContractedSymmetric J _ _ ((SheafOfModules.toSheaf O).map d.hom) V)
    (μcan J O d V)
    (contractedProductSliceLaws J _ _ ((SheafOfModules.toSheaf O).map d.hom) V)) x y W p q

theorem restrMon_unique {U V : C} (g : V ⟶ U) :
    letI := sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d.hom) U
    letI := sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d.hom) V
    ∀ (hF : (R J O d g).Monoidal),
      (∀ (x y : Q J O d U) (W : Over V)
        (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
        (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
        (letI := hF;
          (Functor.LaxMonoidal.μ (R J O d g) x y).toIso.hom.hom.hom.app (op W)
            (μcan J O d V ((R J O d g).obj x) ((R J O d g).obj y) W p q)) =
          μcan J O d U x y ((Over.map g).obj W) p q) →
      hF = restrMon J O d g := by
  letI := sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d.hom) U
  letI := sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d.hom) V
  intro hF hsec
  have ev_comp {S : C} {x y z : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d.hom) S}
      (f : x ⟶ y) (h : y ⟶ z) (W : Over S) (p : x.torsor.sheaf.obj.obj (op W)) :
      (f ≫ h).toIso.hom.hom.hom.app (op W) p =
        h.toIso.hom.hom.hom.app (op W) (f.toIso.hom.hom.hom.app (op W) p) := rfl
  have ev_map {x y : Q J O d U} (f : x ⟶ y) (W : Over V)
      (p : ((R J O d g).obj x).torsor.sheaf.obj.obj (op W)) :
      ((R J O d g).map f).toIso.hom.hom.hom.app (op W) p =
        f.toIso.hom.hom.hom.app (op ((Over.map g).obj W)) p := rfl
  have local_hom_ext {x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d.hom) V}
      {f h : x ⟶ y}
      (S : ∀ W : Over V, Sieve W) (hS : ∀ W, S W ∈ (J.over V) W)
      (test : ∀ {W Z : Over V} (k : Z ⟶ W), S W k →
        ∃ p : x.torsor.sheaf.obj.obj (op Z),
          f.toIso.hom.hom.hom.app (op Z) p = h.toIso.hom.hom.hom.app (op Z) p) : f = h := by
    apply QuotientIso.ext (Iso.ext (Sheaf.Torsor.hom_ext ?_))
    ext X p
    apply (y.torsor.sheaf.property.isSheafFor _ (hS X.unop)).isSeparatedFor.ext
    intro Z k hk
    change y.torsor.sheaf.obj.map k.op (f.toIso.hom.hom.hom.app X p) =
      y.torsor.sheaf.obj.map k.op (h.toIso.hom.hom.hom.app X p)
    rw [← f.toIso.hom.hom.hom.naturality_apply, ← h.toIso.hom.hom.hom.naturality_apply]
    obtain ⟨q, hq⟩ := test k hk
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over V)).obj (((SheafOfModules.toSheaf O).obj d.left).over V)).obj.obj (op Z))
      q (x.torsor.sheaf.obj.map k.op p)
    rw [← ha, f.toIso.hom.map_smul, h.toIso.hom.map_smul, hq]
  let locallyNonempty (x : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d.hom) V)
      (W : Over V) : Sieve W :=
    Sieve.ofObjects (fun Z : {Z : Over V // Nonempty (x.torsor.sheaf.obj.obj (op Z))} => Z.val) W
  have tensor_hom_ext (x y : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d.hom) V)
      {z : sliceQuotientObjects J _ _ ((SheafOfModules.toSheaf O).map d.hom) V}
      {f h : x ⊗ y ⟶ z}
      (test : ∀ (W : Over V) (p : x.torsor.sheaf.obj.obj (op W))
        (q : y.torsor.sheaf.obj.obj (op W)),
        f.toIso.hom.hom.hom.app (op W) (μcan J O d V x y W p q) =
          h.toIso.hom.hom.hom.app (op W) (μcan J O d V x y W p q)) : f = h := by
    apply local_hom_ext (fun W => locallyNonempty x W ⊓ locallyNonempty y W)
      (fun W => (J.over V).intersection_covering (x.torsor.coversTop W) (y.torsor.coversTop W))
    rintro W Z k ⟨⟨⟨X, ⟨p⟩⟩, ⟨i⟩⟩, ⟨⟨Y, ⟨q⟩⟩, ⟨j⟩⟩⟩
    exact ⟨μcan J O d V x y Z (x.torsor.sheaf.obj.map i.op p) (y.torsor.sheaf.obj.map j.op q),
      test Z _ _⟩
  have tensorV {x x' y y' : Q J O d V} (f : x ⟶ x') (h : y ⟶ y')
      (W : Over V) (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)) :
      (f ⊗ₘ h).toIso.hom.hom.hom.app (op W) (μcan J O d V x y W p q) =
        μcan J O d V x' y' W (f.toIso.hom.hom.hom.app (op W) p)
          (h.toIso.hom.hom.hom.app (op W) q) :=
    (contractedProductSliceLaws J _ _ ((SheafOfModules.toSheaf O).map d.hom) V).2.2 f h W p q
  have balanceU {x y : Q J O d U} (W : Over U)
      (a : (((SheafOfModules.toSheaf O).obj d.left).over U).obj.obj (op W))
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)) :
      μcan J O d U x y W
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
            (op W) (Multiplicative.ofAdd a) • p) q =
        abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
          (op W) (Multiplicative.ofAdd a) • μcan J O d U x y W p q :=
    ((contractedProductSliceLaws J _ _ ((SheafOfModules.toSheaf O).map d.hom) U).1.2.1
      x y W a p q).1
  have εeval : ∀ (hG : (R J O d g).Monoidal),
      (∀ (x y : Q J O d U) (W : Over V)
        (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
        (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
        (letI := hG;
          (Functor.LaxMonoidal.μ (R J O d g) x y).toIso.hom.hom.hom.app (op W)
            (μcan J O d V ((R J O d g).obj x) ((R J O d g).obj y) W p q)) =
          μcan J O d U x y ((Over.map g).obj W) p q) →
      ∀ (Z : Over V),
        (letI := hG;
          (Functor.Monoidal.εIso (R J O d g)).hom.toIso.hom.hom.hom.app (op Z)
            ((ecan J O d V).iso.hom.hom.hom.app (op Z)
              (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over V)
                (op Z) (Multiplicative.ofAdd 0)))) =
          (ecan J O d U).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
              (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0)) := by
    intro hG hsecG Z
    letI := hG
    have hsecG' : ∀ (x y : Q J O d U) (W : Over V)
        (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
        (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
        (Functor.LaxMonoidal.μ (R J O d g) x y).toIso.hom.hom.hom.app (op W)
            (μcan J O d V ((R J O d g).obj x) ((R J O d g).obj y) W p q) =
          μcan J O d U x y ((Over.map g).obj W) p q :=
      fun x y W p q => hsecG x y W p q
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over U)).obj (((SheafOfModules.toSheaf O).obj d.left).over U)).obj.obj (op ((Over.map g).obj Z)))
      (((ecan J O d U).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
        (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
          (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0))) :
        (𝟙_ (Q J O d U)).torsor.sheaf.obj.obj (op ((Over.map g).obj Z)))
      (((Functor.CoreMonoidal.ofLaxMonoidal (R J O d g)).εIso.hom.toIso.hom.hom.hom.app (op Z)
        ((ecan J O d V).iso.hom.hom.hom.app (op Z)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over V)
            (op Z) (Multiplicative.ofAdd 0)))) :
        (𝟙_ (Q J O d U)).torsor.sheaf.obj.obj (op ((Over.map g).obj Z)))
    obtain ⟨a0, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U) (op ((Over.map g).obj Z))).surjective a
    obtain ⟨a1, rfl⟩ := Multiplicative.ofAdd.surjective a0
    have hunV : (λ_ ((R J O d g).obj (𝟙_ (Q J O d U)))).hom.toIso.hom.hom.hom.app (op Z)
        (μcan J O d V (𝟙_ (Q J O d V)) ((R J O d g).obj (𝟙_ (Q J O d U))) Z
          ((ecan J O d V).iso.hom.hom.hom.app (op Z)
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over V)
              (op Z) (Multiplicative.ofAdd 0)))
          ((ecan J O d U).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
              (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0)))) =
        (ecan J O d U).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
            (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0)) :=
      (Classical.choose_spec (contractedProductSliceLaws J _ _
        ((SheafOfModules.toSheaf O).map d.hom) V).1.2.2.2.1 _ Z _).1
    have hunU : (λ_ (𝟙_ (Q J O d U))).hom.toIso.hom.hom.hom.app (op ((Over.map g).obj Z))
        (μcan J O d U (𝟙_ (Q J O d U)) (𝟙_ (Q J O d U)) ((Over.map g).obj Z)
          ((ecan J O d U).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
              (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0)))
          ((ecan J O d U).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
              (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0)))) =
        (ecan J O d U).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
            (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0)) :=
      (Classical.choose_spec (contractedProductSliceLaws J _ _
        ((SheafOfModules.toSheaf O).map d.hom) U).1.2.2.2.1 _ _ _).1
    have hlu := (Functor.CoreMonoidal.ofLaxMonoidal (R J O d g)).left_unitality (𝟙_ (Q J O d U))
    have happly := congrArg (fun φ : 𝟙_ (Q J O d V) ⊗ (R J O d g).obj (𝟙_ (Q J O d U)) ⟶
        (R J O d g).obj (𝟙_ (Q J O d U)) =>
        φ.toIso.hom.hom.hom.app (op Z)
          (μcan J O d V (𝟙_ (Q J O d V)) ((R J O d g).obj (𝟙_ (Q J O d U))) Z
            ((ecan J O d V).iso.hom.hom.hom.app (op Z)
              (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over V)
                (op Z) (Multiplicative.ofAdd 0)))
            ((ecan J O d U).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
              (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
                (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0))))) hlu
    have step1 : ((Functor.CoreMonoidal.ofLaxMonoidal (R J O d g)).εIso.hom ▷ (R J O d g).obj (𝟙_ (Q J O d U))).toIso.hom.hom.hom.app (op Z)
        (μcan J O d V (𝟙_ (Q J O d V)) ((R J O d g).obj (𝟙_ (Q J O d U))) Z
          ((ecan J O d V).iso.hom.hom.hom.app (op Z)
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over V)
              (op Z) (Multiplicative.ofAdd 0)))
          ((ecan J O d U).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
              (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0)))) =
        μcan J O d V ((R J O d g).obj (𝟙_ (Q J O d U))) ((R J O d g).obj (𝟙_ (Q J O d U))) Z
          ((Functor.CoreMonoidal.ofLaxMonoidal (R J O d g)).εIso.hom.toIso.hom.hom.hom.app (op Z)
            ((ecan J O d V).iso.hom.hom.hom.app (op Z)
              (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over V)
                (op Z) (Multiplicative.ofAdd 0))))
          ((ecan J O d U).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
              (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0))) := by
      have h := tensorV (f := (Functor.CoreMonoidal.ofLaxMonoidal (R J O d g)).εIso.hom)
        (h := 𝟙 ((R J O d g).obj (𝟙_ (Q J O d U)))) Z
        ((ecan J O d V).iso.hom.hom.hom.app (op Z)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over V)
            (op Z) (Multiplicative.ofAdd 0)))
        ((ecan J O d U).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
            (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0)))
      rw [← MonoidalCategory.tensorHom_id]
      exact h
    have step2 : ((Functor.CoreMonoidal.ofLaxMonoidal (R J O d g)).μIso (𝟙_ (Q J O d U)) (𝟙_ (Q J O d U))).hom.toIso.hom.hom.hom.app (op Z)
        (μcan J O d V ((R J O d g).obj (𝟙_ (Q J O d U))) ((R J O d g).obj (𝟙_ (Q J O d U))) Z
          ((Functor.CoreMonoidal.ofLaxMonoidal (R J O d g)).εIso.hom.toIso.hom.hom.hom.app (op Z)
            ((ecan J O d V).iso.hom.hom.hom.app (op Z)
              (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over V)
                (op Z) (Multiplicative.ofAdd 0))))
          ((ecan J O d U).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
              (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0)))) =
        μcan J O d U (𝟙_ (Q J O d U)) (𝟙_ (Q J O d U)) ((Over.map g).obj Z)
          ((Functor.CoreMonoidal.ofLaxMonoidal (R J O d g)).εIso.hom.toIso.hom.hom.hom.app (op Z)
            ((ecan J O d V).iso.hom.hom.hom.app (op Z)
              (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over V)
                (op Z) (Multiplicative.ofAdd 0))))
          ((ecan J O d U).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
              (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0))) :=
      hsecG' _ _ Z _ _
    have step3 : ((R J O d g).map (λ_ (𝟙_ (Q J O d U))).hom).toIso.hom.hom.hom.app (op Z)
        (μcan J O d U (𝟙_ (Q J O d U)) (𝟙_ (Q J O d U)) ((Over.map g).obj Z)
          ((Functor.CoreMonoidal.ofLaxMonoidal (R J O d g)).εIso.hom.toIso.hom.hom.hom.app (op Z)
            ((ecan J O d V).iso.hom.hom.hom.app (op Z)
              (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over V)
                (op Z) (Multiplicative.ofAdd 0))))
          ((ecan J O d U).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
              (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0)))) =
        (λ_ (𝟙_ (Q J O d U))).hom.toIso.hom.hom.hom.app (op ((Over.map g).obj Z))
          (μcan J O d U (𝟙_ (Q J O d U)) (𝟙_ (Q J O d U)) ((Over.map g).obj Z)
            ((Functor.CoreMonoidal.ofLaxMonoidal (R J O d g)).εIso.hom.toIso.hom.hom.hom.app (op Z)
              ((ecan J O d V).iso.hom.hom.hom.app (op Z)
                (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over V)
                  (op Z) (Multiplicative.ofAdd 0))))
            ((ecan J O d U).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
              (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
                (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0)))) :=
      ev_map _ _ _
    rw [hunV, ev_comp, ev_comp, step1, step2, step3, ← ha, balanceU,
      (λ_ (𝟙_ (Q J O d U))).hom.toIso.hom.map_smul, hunU] at happly
    have ha1 : a1 = 0 := by
      have h1 : abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
            (op ((Over.map g).obj Z)) (Multiplicative.ofAdd a1) =
          abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
            (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0) := by
        apply Sheaf.Torsor.smul_left_injective ((R J O d g).obj (𝟙_ (Q J O d U))).torsor
          ((ecan J O d U).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
              (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0)))
        show _ • _ = _ • _
        have h0 : abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
              (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0) •
            ((ecan J O d U).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
              (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
                (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0))) =
          ((ecan J O d U).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
            (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
              (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0))) := by
          rw [show abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
                (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0) = 1 from by
              simp only [ofAdd_zero, map_one]]
          exact one_smul _ _
        exact happly.symm.trans h0.symm
      have h2 := (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
        (op ((Over.map g).obj Z))).injective h1
      have h3 := congrArg Multiplicative.toAdd h2
      rw [toAdd_ofAdd, toAdd_ofAdd] at h3
      exact h3
    show (Functor.CoreMonoidal.ofLaxMonoidal (R J O d g)).εIso.hom.toIso.hom.hom.hom.app (op Z)
        ((ecan J O d V).iso.hom.hom.hom.app (op Z)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over V)
            (op Z) (Multiplicative.ofAdd 0))) =
      (ecan J O d U).iso.hom.hom.hom.app (op ((Over.map g).obj Z))
        (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
          (op ((Over.map g).obj Z)) (Multiplicative.ofAdd 0))
    rw [← ha, ha1, ofAdd_zero, map_one, one_smul]
  have hsecR : ∀ (x y : Q J O d U) (W : Over V)
      (p : x.torsor.sheaf.obj.obj (op ((Over.map g).obj W)))
      (q : y.torsor.sheaf.obj.obj (op ((Over.map g).obj W))),
      (letI := restrMon J O d g;
        (Functor.LaxMonoidal.μ (R J O d g) x y).toIso.hom.hom.hom.app (op W)
          (μcan J O d V ((R J O d g).obj x) ((R J O d g).obj y) W p q)) =
        μcan J O d U x y ((Over.map g).obj W) p q :=
    fun x y W p q => restrMon_section J O d g x y W p q
  have hμIsoHom : ∀ (x y : Q J O d U),
      (letI := hF; (Functor.Monoidal.μIso (R J O d g) x y).hom) =
        (letI := restrMon J O d g; (Functor.Monoidal.μIso (R J O d g) x y).hom) := by
    intro x y
    apply tensor_hom_ext ((R J O d g).obj x) ((R J O d g).obj y)
    intro W p q
    exact (hsec x y W p q).trans (hsecR x y W p q).symm
  have hεIsoHom : (letI := hF; (Functor.Monoidal.εIso (R J O d g)).hom) =
      (letI := restrMon J O d g; (Functor.Monoidal.εIso (R J O d g)).hom) := by
    apply local_hom_ext (locallyNonempty (𝟙_ (Q J O d V)))
      (fun W => (𝟙_ (Q J O d V)).torsor.coversTop W)
    rintro W Z k ⟨⟨X, ⟨p⟩⟩, ⟨i⟩⟩
    obtain ⟨b, hb⟩ := MulAction.exists_smul_eq
      (((abelianSheafToGrpSheaf (J.over V)).obj (((SheafOfModules.toSheaf O).obj d.left).over V)).obj.obj (op Z))
      ((ecan J O d V).iso.hom.hom.hom.app (op Z)
        (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over V)
          (op Z) (Multiplicative.ofAdd 0)))
      ((𝟙_ (Q J O d V)).torsor.sheaf.obj.map i.op p)
    obtain ⟨b0, rfl⟩ := (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over V) (op Z)).surjective b
    obtain ⟨b1, rfl⟩ := Multiplicative.ofAdd.surjective b0
    refine ⟨(𝟙_ (Q J O d V)).torsor.sheaf.obj.map i.op p, ?_⟩
    have hmsF : ∀ (a : (((abelianSheafToGrpSheaf (J.over V)).obj (((SheafOfModules.toSheaf O).obj d.left).over V)).obj.obj (op Z)))
        (r : (𝟙_ (Q J O d V)).torsor.sheaf.obj.obj (op Z)),
        (letI := hF; (Functor.Monoidal.εIso (R J O d g)).hom).toIso.hom.hom.hom.app (op Z) (a • r) =
          a • (letI := hF; (Functor.Monoidal.εIso (R J O d g)).hom).toIso.hom.hom.hom.app (op Z) r :=
      fun a r => (letI := hF; (Functor.Monoidal.εIso (R J O d g)).hom).toIso.hom.map_smul (op Z) a r
    have hmsR : ∀ (a : (((abelianSheafToGrpSheaf (J.over V)).obj (((SheafOfModules.toSheaf O).obj d.left).over V)).obj.obj (op Z)))
        (r : (𝟙_ (Q J O d V)).torsor.sheaf.obj.obj (op Z)),
        (letI := restrMon J O d g; (Functor.Monoidal.εIso (R J O d g)).hom).toIso.hom.hom.hom.app (op Z) (a • r) =
          a • (letI := restrMon J O d g; (Functor.Monoidal.εIso (R J O d g)).hom).toIso.hom.hom.hom.app (op Z) r :=
      fun a r => (letI := restrMon J O d g; (Functor.Monoidal.εIso (R J O d g)).hom).toIso.hom.map_smul (op Z) a r
    rw [← hb, hmsF, hmsR, εeval hF hsec Z, εeval (restrMon J O d g) hsecR Z]
  have hε : (letI := hF; Functor.LaxMonoidal.ε (R J O d g)) =
      (letI := restrMon J O d g; Functor.LaxMonoidal.ε (R J O d g)) :=
    hεIsoHom
  have hμ : (letI := hF; Functor.LaxMonoidal.μ (R J O d g)) =
      (letI := restrMon J O d g; Functor.LaxMonoidal.μ (R J O d g)) := by
    ext x y
    exact hμIsoHom x y
  have hη : ∀ (a b : (R J O d g).Monoidal),
      (letI := a; Functor.LaxMonoidal.ε (R J O d g)) =
        (letI := b; Functor.LaxMonoidal.ε (R J O d g)) →
      (letI := a; Functor.OplaxMonoidal.η (R J O d g)) =
        (letI := b; Functor.OplaxMonoidal.η (R J O d g)) := by
    intro a b hab
    have h1 : (letI := a;
        Functor.OplaxMonoidal.η (R J O d g) ≫ Functor.LaxMonoidal.ε (R J O d g)) = 𝟙 _ := by
      letI := a
      exact Functor.Monoidal.η_ε _
    have h2 : (letI := b;
        Functor.LaxMonoidal.ε (R J O d g) ≫ Functor.OplaxMonoidal.η (R J O d g)) = 𝟙 _ := by
      letI := b
      exact Functor.Monoidal.ε_η _
    calc (letI := a; Functor.OplaxMonoidal.η (R J O d g))
        = (letI := a; Functor.OplaxMonoidal.η (R J O d g)) ≫
            (letI := b; Functor.LaxMonoidal.ε (R J O d g)) ≫
            (letI := b; Functor.OplaxMonoidal.η (R J O d g)) := by
          rw [show (letI := b; Functor.LaxMonoidal.ε (R J O d g)) ≫
                (letI := b; Functor.OplaxMonoidal.η (R J O d g)) = 𝟙 _ from h2,
            Category.comp_id]
      _ = ((letI := a; Functor.OplaxMonoidal.η (R J O d g)) ≫
            (letI := a; Functor.LaxMonoidal.ε (R J O d g))) ≫
            (letI := b; Functor.OplaxMonoidal.η (R J O d g)) := by
          rw [← Category.assoc, ← hab]
      _ = (letI := b; Functor.OplaxMonoidal.η (R J O d g)) := by
          rw [show (letI := a; Functor.OplaxMonoidal.η (R J O d g)) ≫
                (letI := a; Functor.LaxMonoidal.ε (R J O d g)) = 𝟙 _ from h1,
            Category.id_comp]
  have hδ : ∀ (a b : (R J O d g).Monoidal),
      (∀ (x y : Q J O d U),
        (letI := a; Functor.LaxMonoidal.μ (R J O d g) x y) =
          (letI := b; Functor.LaxMonoidal.μ (R J O d g) x y)) →
      (letI := a; Functor.OplaxMonoidal.δ (R J O d g)) =
        (letI := b; Functor.OplaxMonoidal.δ (R J O d g)) := by
    intro a b hab
    ext x y
    have h1 : (letI := a;
        Functor.OplaxMonoidal.δ (R J O d g) x y ≫ Functor.LaxMonoidal.μ (R J O d g) x y) = 𝟙 _ := by
      letI := a
      exact Functor.Monoidal.δ_μ _ _ _
    have h2 : (letI := b;
        Functor.LaxMonoidal.μ (R J O d g) x y ≫ Functor.OplaxMonoidal.δ (R J O d g) x y) = 𝟙 _ := by
      letI := b
      exact Functor.Monoidal.μ_δ _ _ _
    calc (letI := a; Functor.OplaxMonoidal.δ (R J O d g) x y)
        = (letI := a; Functor.OplaxMonoidal.δ (R J O d g) x y) ≫
            (letI := b; Functor.LaxMonoidal.μ (R J O d g) x y) ≫
            (letI := b; Functor.OplaxMonoidal.δ (R J O d g) x y) := by
          rw [show (letI := b; Functor.LaxMonoidal.μ (R J O d g) x y) ≫
                (letI := b; Functor.OplaxMonoidal.δ (R J O d g) x y) = 𝟙 _ from h2,
            Category.comp_id]
      _ = ((letI := a; Functor.OplaxMonoidal.δ (R J O d g) x y) ≫
            (letI := a; Functor.LaxMonoidal.μ (R J O d g) x y)) ≫
            (letI := b; Functor.OplaxMonoidal.δ (R J O d g) x y) := by
          rw [← Category.assoc, ← hab x y]
      _ = (letI := b; Functor.OplaxMonoidal.δ (R J O d g) x y) := by
          rw [show (letI := a; Functor.OplaxMonoidal.δ (R J O d g) x y) ≫
                (letI := a; Functor.LaxMonoidal.μ (R J O d g) x y) = 𝟙 _ from h1,
            Category.id_comp]
  exact Functor.Monoidal.ext hε hμ (hη hF (restrMon J O d g) hε)
    (hδ hF (restrMon J O d g) (fun x y => hμIsoHom x y))

theorem scalar_ring_laws_aux (U : C) :
    letI := sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d.hom) U
    letI := sliceContractedSymmetric J _ _ ((SheafOfModules.toSheaf O).map d.hom) U
    (∀ (s t r : O.obj.obj (op U)) (x : Q J O d U),
      (moduleScalarMul d.hom U (s * t) r).hom.app x ≫
          (moduleScalarMul d.hom U s t).hom.app ((moduleScalar d.hom U r).obj x) =
        eqToHom (congrArg (fun a => (moduleScalar d.hom U a).obj x) (_root_.mul_assoc s t r)) ≫
          (moduleScalarMul d.hom U s (t * r)).hom.app x ≫
          (moduleScalar d.hom U s).map ((moduleScalarMul d.hom U t r).hom.app x)) ∧
    (∀ (s : O.obj.obj (op U)) (x : Q J O d U),
      (moduleScalarMul d.hom U 1 s).hom.app x ≫
          (moduleScalarOne d.hom U).hom.app ((moduleScalar d.hom U s).obj x) =
        eqToHom (congrArg (fun a => (moduleScalar d.hom U a).obj x) (_root_.one_mul s))) ∧
    (∀ (s : O.obj.obj (op U)) (x : Q J O d U),
      (moduleScalarMul d.hom U s 1).hom.app x ≫
          (moduleScalar d.hom U s).map ((moduleScalarOne d.hom U).hom.app x) =
        eqToHom (congrArg (fun a => (moduleScalar d.hom U a).obj x) (_root_.mul_one s))) := by
  letI := sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d.hom) U
  letI := sliceContractedSymmetric J _ _ ((SheafOfModules.toSheaf O).map d.hom) U
  have hbal : ∀ (x y : Q J O d U) (W : Over U)
      (a : (((SheafOfModules.toSheaf O).obj d.left).over U).obj.obj (op W))
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      μcan J O d U x y W
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
            (op W) (Multiplicative.ofAdd a) • p) q =
        abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
          (op W) (Multiplicative.ofAdd a) • μcan J O d U x y W p q := by
    intro x y W a p q
    exact ((contractedProductSliceLaws J ((SheafOfModules.toSheaf O).obj d.left)
      ((SheafOfModules.toSheaf O).obj d.right) ((SheafOfModules.toSheaf O).map d.hom) U).1.2.1
        x y W a p q).1
  have hunit : ∀ (x : Q J O d U) (W : Over U)
      (p : x.torsor.sheaf.obj.obj (op W)),
      (λ_ x).hom.toIso.hom.hom.hom.app (op W)
        (μcan J O d U _ x W ((ecan J O d U).iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over U)
            (op W) (Multiplicative.ofAdd 0))) p) = p := by
    intro x W p
    exact (Classical.choose_spec (contractedProductSliceLaws J
      ((SheafOfModules.toSheaf O).obj d.left) ((SheafOfModules.toSheaf O).obj d.right)
      ((SheafOfModules.toSheaf O).map d.hom) U).1.2.2.2.1 x W p).1
  letI : ∀ s : O.obj.obj (op U), (moduleScalar d.hom U s).Braided :=
    fun s => moduleScalarBraided d.hom U s
  have h := moduleScalar_ring_laws (J := J) (O := O) d.hom U
    (μcan J O d U) (ecan J O d U) hbal hunit rfl
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem rho_laws_aux :
    letI : ∀ c : C, MonoidalCategory (Q J O d c) :=
      fun c => sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d.hom) c
    letI : ∀ c : C, SymmetricCategory (Q J O d c) :=
      fun c => sliceContractedSymmetric J _ _ ((SheafOfModules.toSheaf O).map d.hom) c
    letI : ∀ {U V : C} (g : V ⟶ U), (R J O d g).Monoidal :=
      fun g => restrMon J O d g
    letI : ∀ (c : C) (s : O.obj.obj (op c)), (S J O d c s).Braided :=
      fun c s => moduleScalarBraided d.hom c s
    (∀ (c₀ c₁ : C) (f : c₁ ⟶ c₀) (s t : O.obj.obj (op c₀)) (x : Q J O d c₀),
      (scalarRestrictionIso d.hom f (s * t)).hom.app x ≫
          eqToHom (congrArg
            (fun a => (S J O d c₁ a).obj ((R J O d f).obj x))
            (map_mul (O.obj.map f.op).hom s t)) ≫
          (moduleScalarMul d.hom c₁ (O.obj.map f.op s) (O.obj.map f.op t)).hom.app
            ((R J O d f).obj x) =
        (R J O d f).map ((moduleScalarMul d.hom c₀ s t).hom.app x) ≫
          (scalarRestrictionIso d.hom f s).hom.app ((S J O d c₀ t).obj x) ≫
          (S J O d c₁ (O.obj.map f.op s)).map ((scalarRestrictionIso d.hom f t).hom.app x)) ∧
    (∀ (c₀ c₁ : C) (f : c₁ ⟶ c₀) (x : Q J O d c₀),
      (scalarRestrictionIso d.hom f 1).hom.app x ≫
          eqToHom (congrArg
            (fun a => (S J O d c₁ a).obj ((R J O d f).obj x))
            (map_one (O.obj.map f.op).hom)) ≫
          (moduleScalarOne d.hom c₁).hom.app ((R J O d f).obj x) =
        (R J O d f).map ((moduleScalarOne d.hom c₀).hom.app x)) ∧
    (∀ (c₀ : C) (s : O.obj.obj (op c₀)) (x : Q J O d c₀),
      (scalarRestrictionIso d.hom (𝟙 c₀) s).hom.app x ≫
          eqToHom (congrArg
            (fun a => (S J O d c₀ a).obj ((R J O d (𝟙 c₀)).obj x))
            (O.obj.map_id_apply (op c₀) s)) ≫
          (S J O d c₀ s).map (((abelianQuotientStack J _ _
            ((SheafOfModules.toSheaf O).map d.hom)).mapId ⟨op c₀⟩).hom.toNatTrans.app x) =
        ((abelianQuotientStack J _ _
          ((SheafOfModules.toSheaf O).map d.hom)).mapId ⟨op c₀⟩).hom.toNatTrans.app
            ((S J O d c₀ s).obj x)) ∧
    (∀ (c₀ c₁ c₂ : C) (f : c₁ ⟶ c₀) (g : c₂ ⟶ c₁) (s : O.obj.obj (op c₀)) (x : Q J O d c₀),
      (scalarRestrictionIso d.hom (g ≫ f) s).hom.app x ≫
          eqToHom (congrArg
            (fun a => (S J O d c₂ a).obj ((R J O d (g ≫ f)).obj x))
            (O.obj.map_comp_apply f.op g.op s)) ≫
          (S J O d c₂ (O.obj.map g.op (O.obj.map f.op s))).map
            (((abelianQuotientStack J _ _
              ((SheafOfModules.toSheaf O).map d.hom)).mapComp
                f.op.toLoc g.op.toLoc).hom.toNatTrans.app x) =
        ((abelianQuotientStack J _ _
          ((SheafOfModules.toSheaf O).map d.hom)).mapComp
            f.op.toLoc g.op.toLoc).hom.toNatTrans.app ((S J O d c₀ s).obj x) ≫
          (R J O d g).map ((scalarRestrictionIso d.hom f s).hom.app x) ≫
          (scalarRestrictionIso d.hom g (O.obj.map f.op s)).hom.app
            ((R J O d f).obj x)) := by
  letI : ∀ c : C, MonoidalCategory (Q J O d c) :=
    fun c => sliceContractedMonoidal J _ _ ((SheafOfModules.toSheaf O).map d.hom) c
  letI : ∀ c : C, SymmetricCategory (Q J O d c) :=
    fun c => sliceContractedSymmetric J _ _ ((SheafOfModules.toSheaf O).map d.hom) c
  have hbal : ∀ (c : C) (x y : Q J O d c) (W : Over c)
      (a : (((SheafOfModules.toSheaf O).obj d.left).over c).obj.obj (op W))
      (p : x.torsor.sheaf.obj.obj (op W)) (q : y.torsor.sheaf.obj.obj (op W)),
      μcan J O d c x y W
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over c)
            (op W) (Multiplicative.ofAdd a) • p) q =
        abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over c)
          (op W) (Multiplicative.ofAdd a) • μcan J O d c x y W p q := by
    intro c x y W a p q
    exact ((contractedProductSliceLaws J ((SheafOfModules.toSheaf O).obj d.left)
      ((SheafOfModules.toSheaf O).obj d.right) ((SheafOfModules.toSheaf O).map d.hom) c).1.2.1
        x y W a p q).1
  have hunit : ∀ (c : C) (x : Q J O d c) (W : Over c)
      (p : x.torsor.sheaf.obj.obj (op W)),
      (λ_ x).hom.toIso.hom.hom.hom.app (op W)
        (μcan J O d c _ x W ((ecan J O d c).iso.hom.hom.hom.app (op W)
          (abelianSheafToGrpSheafObjEquiv (((SheafOfModules.toSheaf O).obj d.left).over c)
            (op W) (Multiplicative.ofAdd 0))) p) = p := by
    intro c x W p
    exact (Classical.choose_spec (contractedProductSliceLaws J
      ((SheafOfModules.toSheaf O).obj d.left) ((SheafOfModules.toSheaf O).obj d.right)
      ((SheafOfModules.toSheaf O).map d.hom) c).1.2.2.2.1 x W p).1
  letI : ∀ {U V : C} (g : V ⟶ U), (R J O d g).Monoidal :=
    fun g => restrMon J O d g
  letI : ∀ (c : C) (s : O.obj.obj (op c)), (S J O d c s).Braided :=
    fun c s => moduleScalarBraided d.hom c s
  have h := moduleScalar_restriction_laws (J := J) (O := O) d.hom
    (fun c => μcan J O d c) (fun c => ecan J O d c) hbal hunit rfl
    (fun {U V} g => restrMon J O d g)
    (fun {U V} g s => scalarRestrictionIso d.hom g s)
    (by intro U V g x y W p q; exact restrMon_section J O d g x y W p q)
    (by intro U V g s x W p; exact scalarRestrictionIso_gen d.hom g s x W p)
  exact ⟨h.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩


lemma natIso_inv_app'' {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (e : F ≅ G) (X : C) :
    e.inv.app X = inv (e.hom.app X) := by
  rw [(Iso.app_inv e X).symm]
  symm
  apply IsIso.inv_eq_of_hom_inv_id
  exact (e.app X).hom_inv_id


end ScalarDiagramProbe

end HodgeAtoms.Stack
