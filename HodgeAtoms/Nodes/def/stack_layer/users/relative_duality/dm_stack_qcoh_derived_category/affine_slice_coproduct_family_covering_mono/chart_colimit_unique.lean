module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono.algspace_sheaf_coproduct_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_cover_descent
import StacksFrontier.CategoryTheory.Sites.CoproductUniversality
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Uniqueness half of the coproduct chart from an algebraic-space coproduct: a chart map out
of a chart over `U` presented by an algebraic-space coproduct of the underlying algebraic
spaces of the family, whose legs over `U` are compatible with the coproduct inclusions, is
determined by its composites with the legs. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono_exists.chart_colimit_unique"]
theorem affineSlice_chartCoproduct_unique_of_algSpaceCoproduct (X : StackInGroupoids.{u})
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (n : ℕ) (W' : Fin n → Over U)
    (S : AlgSpace.{u}) (inj : ∀ k, (W' k).left.V ⟶ S)
    (hcol : IsColimit (Cofan.mk S inj))
    (Vchart : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (leg : ∀ k, (W' k).left ⟶ Vchart) (hV : Vchart ⟶ U)
    (ψ : Vchart.V ≅ S)
    (hφ : ∀ k, EtaleSiteHom.φ (leg k) ≫ ψ.hom = inj k)
    (hleg : ∀ k, leg k ≫ hV = (W' k).hom)
    (Z' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (g1 g2 : Vchart ⟶ Z') (g : ∀ k, (W' k).left ⟶ Z')
    (hg1 : ∀ k, leg k ≫ g1 = g k) (hg2 : ∀ k, leg k ≫ g2 = g k) :
    g1 = g2 := by
  have hφfac : ∀ (gi : Vchart ⟶ Z'), (∀ k, leg k ≫ gi = g k) →
      ∀ k, inj k ≫ (ψ.inv ≫ EtaleSiteHom.φ gi) = EtaleSiteHom.φ (g k) := by
    intro gi hgi k
    calc inj k ≫ (ψ.inv ≫ EtaleSiteHom.φ gi)
        = (EtaleSiteHom.φ (leg k) ≫ ψ.hom) ≫ (ψ.inv ≫ EtaleSiteHom.φ gi) := by
          rw [hφ k]
      _ = EtaleSiteHom.φ (leg k) ≫ EtaleSiteHom.φ gi := by
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = EtaleSiteHom.φ (g k) := congrArg EtaleSiteHom.φ (hgi k)
  have hSeq : ψ.inv ≫ EtaleSiteHom.φ g1 = ψ.inv ≫ EtaleSiteHom.φ g2 := by
    apply hcol.hom_ext
    intro j
    obtain ⟨j⟩ := j
    show inj j ≫ ψ.inv ≫ EtaleSiteHom.φ g1 = inj j ≫ ψ.inv ≫ EtaleSiteHom.φ g2
    rw [hφfac g1 hg1 j, hφfac g2 hg2 j]
  have hφeq : EtaleSiteHom.φ g1 = EtaleSiteHom.φ g2 := by
    calc EtaleSiteHom.φ g1 = ψ.hom ≫ (ψ.inv ≫ EtaleSiteHom.φ g1) :=
          (Iso.hom_inv_id_assoc ψ _).symm
      _ = ψ.hom ≫ (ψ.inv ≫ EtaleSiteHom.φ g2) := by rw [hSeq]
      _ = EtaleSiteHom.φ g2 := Iso.hom_inv_id_assoc ψ _
  have hshcol : Nonempty (IsColimit (Cofan.mk
      (⟨S.obj, S.property.isSheaf⟩ : Sheaf Scheme.fppfTopology.{u} (Type u))
      (fun k => (ObjectProperty.homMk (inj k).hom :
        (⟨(W' k).left.V.obj, (W' k).left.V.property.isSheaf⟩ :
          Sheaf Scheme.fppfTopology.{u} (Type u)) ⟶
        ⟨S.obj, S.property.isSheaf⟩)))) := by
    obtain ⟨P0, leg0, ⟨hP0⟩, hPalg⟩ := affineSlice_sheafCoproduct_isAlgebraicSpace
      (fun k => (W' k).left.V)
    let S0 : AlgSpace.{u} := ⟨P0.obj, hPalg⟩
    let ι0 : ∀ k, (W' k).left.V ⟶ S0 := fun k => ObjectProperty.homMk (leg0 k).hom
    let Φ : AlgSpace.{u} ⥤ Sheaf Scheme.fppfTopology.{u} (Type u) :=
      { obj := fun Y => ⟨Y.obj, Y.property.isSheaf⟩
        map := fun f => ObjectProperty.homMk f.hom
        map_id := fun Y => by
          apply ObjectProperty.hom_ext
          simp
        map_comp := fun f g => by
          apply ObjectProperty.hom_ext
          simp }
    have hΦι : ∀ k, Φ.map (ι0 k) = leg0 k :=
      fun k => ObjectProperty.homMk_eta (leg0 k)
    have hΦhom : ∀ {Y Z : AlgSpace.{u}} (f : Y ⟶ Z), (Φ.map f).hom = f.hom :=
      fun f => rfl
    have h0 : IsColimit (Cofan.mk S0 ι0) := by
      refine Cofan.IsColimit.mk (Cofan.mk S0 ι0)
        (fun s => ObjectProperty.homMk
          (hP0.desc (Cofan.mk _ (fun j => Φ.map (s.inj j)))).hom) ?_ ?_
      · intro s j
        have hfac : leg0 j ≫ hP0.desc (Cofan.mk _ (fun i => Φ.map (s.inj i))) =
            Φ.map (s.inj j) := by
          have h := hP0.fac (Cofan.mk _ (fun i => Φ.map (s.inj i))) (Discrete.mk j)
          simpa using h
        have hhom : (leg0 j).hom ≫
            (hP0.desc (Cofan.mk _ (fun i => Φ.map (s.inj i)))).hom =
            (s.inj j).hom := by
          have h := congrArg (fun f : Φ.obj ((W' j).left.V) ⟶ Φ.obj s.pt => f.hom) hfac
          simpa [hΦhom] using h
        apply ObjectProperty.hom_ext
        show (leg0 j).hom ≫
            (hP0.desc (Cofan.mk _ (fun i => Φ.map (s.inj i)))).hom = (s.inj j).hom
        exact hhom
      · intro s m hm
        have hm' : ∀ j, leg0 j ≫ Φ.map m = Φ.map (s.inj j) := by
          intro j
          have h := congrArg Φ.map (hm j)
          rw [Φ.map_comp] at h
          simpa [hΦι] using h
        have huniq := hP0.uniq (Cofan.mk _ (fun j => Φ.map (s.inj j))) (Φ.map m)
          (fun ⟨j⟩ => by simpa using hm' j)
        apply ObjectProperty.hom_ext
        have h := congrArg (fun f : Φ.obj S0 ⟶ Φ.obj s.pt => f.hom) huniq
        simpa [hΦhom] using h
    let e1 : S ⟶ S0 := hcol.desc (Cofan.mk S0 ι0)
    have he1 : ∀ k, inj k ≫ e1 = ι0 k := fun k => by
      have h := hcol.fac (Cofan.mk S0 ι0) (Discrete.mk k)
      simpa using h
    let e2 : S0 ⟶ S := h0.desc (Cofan.mk S inj)
    have he2 : ∀ k, ι0 k ≫ e2 = inj k := fun k => by
      have h := h0.fac (Cofan.mk S inj) (Discrete.mk k)
      simpa using h
    have h12 : e1 ≫ e2 = 𝟙 S := by
      have h := hcol.uniq (Cofan.mk S inj) (e1 ≫ e2) (fun ⟨j⟩ => by
        show inj j ≫ (e1 ≫ e2) = inj j
        rw [← Category.assoc, he1 j, he2 j])
      rwa [IsColimit.desc_self] at h
    have h21 : e2 ≫ e1 = 𝟙 S0 := by
      have h := h0.uniq (Cofan.mk S0 ι0) (e2 ≫ e1) (fun ⟨j⟩ => by
        show ι0 j ≫ (e2 ≫ e1) = ι0 j
        rw [← Category.assoc, he2 j, he1 j])
      rwa [IsColimit.desc_self] at h
    let eIso : P0 ≅ (⟨S.obj, S.property.isSheaf⟩ : Sheaf Scheme.fppfTopology.{u} (Type u)) :=
      { hom := Φ.map e2
        inv := Φ.map e1
        hom_inv_id := by
          show Φ.map e2 ≫ Φ.map e1 = 𝟙 _
          rw [← Φ.map_comp, h21]
          exact Φ.map_id S0
        inv_hom_id := by
          show Φ.map e1 ≫ Φ.map e2 = 𝟙 _
          rw [← Φ.map_comp, h12]
          exact Φ.map_id S }
    refine ⟨IsColimit.ofIsoColimit hP0 (Cofan.ext eIso (fun k => ?_))⟩
    show leg0 k ≫ Φ.map e2 = Φ.map (inj k)
    rw [← hΦι k, ← Φ.map_comp, he2 k]
  have hsieve : ∀ (T : Scheme.{u}ᵒᵖ) (x : Vchart.V.obj.obj T),
      (⨆ k, Subfunctor.range (inj k).hom).sieveOfSection (ψ.hom.hom.app T x) ∈
        Scheme.fppfTopology.{u} T.unop := by
    intro T x
    obtain ⟨hshcol⟩ := hshcol
    exact Stacks.CategoryTheory.Sheaf.sieveOfSection_iSup_range_mem Scheme.fppfTopology.{u}
      (fun k => (ObjectProperty.homMk (inj k).hom :
        (⟨(W' k).left.V.obj, (W' k).left.V.property.isSheaf⟩ :
          Sheaf Scheme.fppfTopology.{u} (Type u)) ⟶
        ⟨S.obj, S.property.isSheaf⟩)) hshcol T (ψ.hom.hom.app T x)
  cases g1 with | mk φ1 iso1 =>
  cases g2 with | mk φ2 iso2 =>
  change φ1 = φ2 at hφeq
  subst hφeq
  set a1 : EtaleSiteHom Vchart Z' := ⟨φ1, iso1⟩ with ha1def
  set a2 : EtaleSiteHom Vchart Z' := ⟨φ1, iso2⟩ with ha2def
  refine EtaleSiteHom.ext_α rfl (fun T x => ?_)
  apply heq_of_eq
  have hR := hsieve T x
  have hfamcov : Sieve.ofArrows
      (fun p : Σ V : Scheme.{u}, {g : V ⟶ T.unop //
        ((⨆ k, Subfunctor.range (inj k).hom).sieveOfSection
          (ψ.hom.hom.app T x)).arrows g} => p.1)
      (fun p => p.2.1) ∈ Scheme.fppfTopology.{u} T.unop := by
    convert hR using 1
    refine le_antisymm ?_ ?_
    · intro V g hg
      obtain ⟨p, h, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hg
      exact ((⨆ k, Subfunctor.range (inj k).hom).sieveOfSection
        (ψ.hom.hom.app T x)).downward_closed p.2.property h
    · intro V g hg
      exact (Sieve.mem_ofArrows_iff _ _ _).mpr ⟨⟨V, g, hg⟩, 𝟙 _, by simp⟩
  have heq := Pseudofunctor.isEquivalence_toDescentData (F := X.toSchPseudofunctor)
    (f := fun p : Σ V : Scheme.{u}, {g : V ⟶ T.unop //
      ((⨆ k, Subfunctor.range (inj k).hom).sieveOfSection
        (ψ.hom.hom.app T x)).arrows g} => p.2.1) hfamcov
  have key : ∀ p : Σ V : Scheme.{u}, {g : V ⟶ T.unop //
        ((⨆ k, Subfunctor.range (inj k).hom).sieveOfSection
          (ψ.hom.hom.app T x)).arrows g},
      (X.toSchPseudofunctor.map p.2.1.op.toLoc).toFunctor.map (a1.α T x).hom =
        (X.toSchPseudofunctor.map p.2.1.op.toLoc).toFunctor.map (a2.α T x).hom := by
    rintro ⟨T', u, hu⟩
    set x' : Vchart.V.obj.obj (op T') := Vchart.V.obj.map u.op x with hx'def
    have hs' : S.obj.map u.op (ψ.hom.hom.app T x) ∈
        (⨆ k, Subfunctor.range (inj k).hom).obj (op T') := hu
    rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hs'
    obtain ⟨k, w, hw⟩ := hs'
    have hψinj : Function.Injective (ψ.hom.hom.app (op T')) := by
      apply Function.LeftInverse.injective (g := ψ.inv.hom.app (op T'))
      intro z
      have h := congrArg (fun mm : Vchart.V ⟶ Vchart.V => mm.hom.app (op T') z)
        ψ.hom_inv_id
      exact h
    have hpt : (EtaleSiteHom.φ (leg k)).hom.app (op T') w = x' := by
      apply hψinj
      have step1 : ψ.hom.hom.app (op T')
            ((EtaleSiteHom.φ (leg k)).hom.app (op T') w) =
          (inj k).hom.app (op T') w := by
        have hh := congrArg (fun mm : (W' k).left.V ⟶ S => mm.hom.app (op T') w) (hφ k)
        exact hh
      rw [step1, hw]
      exact (NatTrans.naturality_apply ψ.hom.hom u.op x).symm
    have hαx' : (a1.α (op T') x').hom = (a2.α (op T') x').hom := by
      have e1 : (EtaleSiteHom.α (leg k ≫ a1) (op T') w).hom ≍
          (EtaleSiteHom.α (g k) (op T') w).hom := by
        rw [hg1 k]
      have e2 : (EtaleSiteHom.α (leg k ≫ a2) (op T') w).hom ≍
          (EtaleSiteHom.α (g k) (op T') w).hom := by
        rw [hg2 k]
      have c1 := EtaleSiteHom.comp_α_hom (leg k) a1 (op T') w
      have c2 := EtaleSiteHom.comp_α_hom (leg k) a2 (op T') w
      have f1 : (EtaleSiteHom.α (leg k) (op T') w).hom ≫
            (a1.α (op T') ((EtaleSiteHom.φ (leg k)).hom.app (op T') w)).hom ≍
          (EtaleSiteHom.α (g k) (op T') w).hom :=
        (heq_of_eq c1).symm.trans e1
      have f2 : (EtaleSiteHom.α (leg k) (op T') w).hom ≫
            (a2.α (op T') ((EtaleSiteHom.φ (leg k)).hom.app (op T') w)).hom ≍
          (EtaleSiteHom.α (g k) (op T') w).hom :=
        (heq_of_eq c2).symm.trans e2
      have hαw : (a1.α (op T') ((EtaleSiteHom.φ (leg k)).hom.app (op T') w)).hom =
          (a2.α (op T') ((EtaleSiteHom.φ (leg k)).hom.app (op T') w)).hom :=
        (cancel_epi (EtaleSiteHom.α (leg k) (op T') w).hom).mp (eq_of_heq (f1.trans f2.symm))
      have congr1 := EtaleSiteHom.α_hom_congr a1 (op T') hpt
      have congr2 := EtaleSiteHom.α_hom_congr a2 (op T') hpt
      let fhpt : (ULift.up (Discrete.mk
          ((EtaleSiteHom.φ (leg k)).hom.app (op T') w))) ⟶
          ULift.up (Discrete.mk x') := ⟨hpt⟩
      haveI : IsIso fhpt := ⟨⟨⟨hpt.symm⟩, Discrete.hom_eq, Discrete.hom_eq⟩⟩
      have hfin : (Vchart.v.app ⟨op T'⟩).toFunctor.map fhpt ≫ (a1.α (op T') x').hom =
          (Vchart.v.app ⟨op T'⟩).toFunctor.map fhpt ≫ (a2.α (op T') x').hom := by
        calc (Vchart.v.app ⟨op T'⟩).toFunctor.map fhpt ≫ (a1.α (op T') x').hom
            = (a1.α (op T') ((EtaleSiteHom.φ (leg k)).hom.app (op T') w)).hom ≫
                (Z'.v.app ⟨op T'⟩).toFunctor.map
                  (⟨congrArg (a1.φ.hom.app (op T')) hpt⟩ :
                    (ULift.up (Discrete.mk
                      (a1.φ.hom.app (op T')
                        ((EtaleSiteHom.φ (leg k)).hom.app (op T') w)))) ⟶
                      ULift.up (Discrete.mk (a1.φ.hom.app (op T') x'))) := congr1
          _ = (a2.α (op T') ((EtaleSiteHom.φ (leg k)).hom.app (op T') w)).hom ≫
                (Z'.v.app ⟨op T'⟩).toFunctor.map
                  (⟨congrArg (a1.φ.hom.app (op T')) hpt⟩ :
                    (ULift.up (Discrete.mk
                      (a1.φ.hom.app (op T')
                        ((EtaleSiteHom.φ (leg k)).hom.app (op T') w)))) ⟶
                      ULift.up (Discrete.mk (a1.φ.hom.app (op T') x'))) := by
              rw [hαw]
          _ = (Vchart.v.app ⟨op T'⟩).toFunctor.map fhpt ≫ (a2.α (op T') x').hom :=
              congr2.symm
      exact (cancel_epi _).mp hfin
    have nat1 := EtaleSiteHom.α_naturality a1 u.op x
    have nat2 := EtaleSiteHom.α_naturality a2 u.op x
    have e : (Vchart.v.naturality u.op.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk x)) ≫
        (X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map (a1.α T x).hom =
      (Vchart.v.naturality u.op.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk x)) ≫
        (X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map (a2.α T x).hom := by
      rw [nat1, nat2, hαx']
    exact (cancel_epi _).mp e
  have hmap : (X.toSchPseudofunctor.toDescentData
        (fun p : Σ V : Scheme.{u}, {g : V ⟶ T.unop //
          ((⨆ k, Subfunctor.range (inj k).hom).sieveOfSection
            (ψ.hom.hom.app T x)).arrows g} => p.2.1)).map (a1.α T x).hom =
      (X.toSchPseudofunctor.toDescentData
        (fun p : Σ V : Scheme.{u}, {g : V ⟶ T.unop //
          ((⨆ k, Subfunctor.range (inj k).hom).sieveOfSection
            (ψ.hom.hom.app T x)).arrows g} => p.2.1)).map (a2.α T x).hom := by
    apply Pseudofunctor.DescentData.hom_ext
    intro p
    exact key p
  exact heq.faithful.map_injective hmap

end HodgeAtoms.Stack
