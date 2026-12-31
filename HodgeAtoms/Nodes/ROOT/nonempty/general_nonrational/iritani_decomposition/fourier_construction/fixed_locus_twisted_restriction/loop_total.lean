module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_classified
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_curve_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
local notation "tot" => HodgeAtoms.markedCurveTotalMap
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "cm(" x ")" => CoGrothendieck.map x


/-- Conjugate a natural symmetry by a presentation of the marked curve. -/
theorem bigJFixed_loop_total_nat {W Q : StackInGroupoids.{0}} {n : ℕ}
    (A : CoGrothendieck (St W) ⥤ CoGrothendieck (markedCurveStack n))
    (Z : CoGrothendieck (St W) ⥤ Scheme.{0})
    (w : St Q ⟶ St W) (E : Z ≅ Z)
    (t : ∀ z, (familyOf (A.obj z).fiber).space.left.obj ≅ yoneda.obj (Z.obj z))
    (b : ∀ z, Z.obj z ⟶ (A.obj z).base)
    (m : ∀ z, Fin n → ((A.obj z).base ⟶ Z.obj z))
    (ht : ∀ z, (t z).hom ≫ yoneda.map (b z) = (familyOf (A.obj z).fiber).space.hom.hom)
    (hs : ∀ z j, ((familyOf (A.obj z).fiber).marking j).hom ≫ (t z).hom = yoneda.map (m z j))
    (hn : ∀ {z u} (f : z ⟶ u), tot (A.map f) ≫ (t u).hom = (t z).hom ≫ yoneda.map (Z.map f))
    (hb : ∀ z, E.hom.app z ≫ b z = b z)
    (hm : ∀ z j, m z j ≫ E.hom.app z = m z j)
    (hw : ∀ z, E.hom.app (cm(w).obj z) = 𝟙 _) :
    ∃ L : A ≅ A, (∀ z, (L.hom.app z).base = 𝟙 (A.obj z).base) ∧
      (∀ z, L.hom.app (cm(w).obj z) = 𝟙 _) ∧
      ∀ z, tot (L.hom.app z) ≫ (t z).hom = (t z).hom ≫ yoneda.map (E.hom.app z) := by
  have hi (z) : ∃ i : A.obj z ≅ A.obj z, i.hom.base = 𝟙 (A.obj z).base ∧
      tot i.hom ≫ (t z).hom = (t z).hom ≫ yoneda.map (E.hom.app z) := by
    let d := t z ≪≫ yoneda.mapIso (E.app z) ≪≫ (t z).symm
    have hd : d.hom ≫ (t z).hom = (t z).hom ≫ yoneda.map (E.hom.app z) := by
      simp [d]
    obtain ⟨i,hi,he⟩ := bigJFixed_loop_curve_iso (x := A.obj z) (y := A.obj z)
      (Iso.refl _) d (by
        erw [← ht,← Category.assoc,hd,Category.assoc,← yoneda.map_comp,hb,Iso.refl_hom,
          yoneda.map_id,Category.comp_id]
        rfl) (by
        intro j
        apply (cancel_mono (t z).hom).mp
        erw [Category.assoc,hd,← Category.assoc,hs,← yoneda.map_comp,hm])
    exact ⟨i,hi,by rw [he,hd]⟩
  choose i hi he using hi
  let L : A ≅ A := NatIso.ofComponents i (fun {z u} f => by
    apply HodgeAtoms.markedCurveArrow_ext
    · change (A.map f).base ≫ (i u).hom.base = (i z).hom.base ≫ (A.map f).base
      rw [hi,hi,Category.id_comp,Category.comp_id]
    · rw [HodgeAtoms.markedCurveTotalMap_comp,HodgeAtoms.markedCurveTotalMap_comp]
      apply (cancel_mono (t u).hom).mp
      rw [Category.assoc,he,← Category.assoc,hn,Category.assoc (tot (i z).hom),hn,← Category.assoc,he,
        Category.assoc,Category.assoc,← yoneda.map_comp,← yoneda.map_comp,E.hom.naturality])
  refine ⟨L,hi,?_,he⟩
  intro z
  change (i (cm(w).obj z)).hom = 𝟙 _
  apply HodgeAtoms.markedCurveArrow_ext (hi _)
  apply (cancel_mono (t (cm(w).obj z)).hom).mp
  rw [he,hw,yoneda.map_id,Category.comp_id,HodgeAtoms.markedCurveTotalMap_id,Category.id_comp]

/-- Transport a normalized symmetry of stable curves to the prestable chart. -/
theorem bigJFixed_loop_total {W Q : StackInGroupoids.{0}}
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {P : PrestableTheory Y n β} (μ : P.CurveModel)
    (τ : St W ⟶ St (stableMapDMRealization Y n β).X) (w : St Q ⟶ St W)
    (E : cm(τ) ⋙ stableMapCurve Y n β ≅ cm(τ) ⋙ stableMapCurve Y n β)
    (hb : ∀ z, E.hom.app z ≫ stableMapCurveBase (cm(τ).obj z) = stableMapCurveBase (cm(τ).obj z))
    (hm : ∀ z j, (stableMapCurveMark j (cm(τ).obj z)).1 ≫ E.hom.app z =
      (stableMapCurveMark j (cm(τ).obj z)).1)
    (hw : ∀ z, E.hom.app (cm(w).obj z) = 𝟙 _) :
    ∃ η : τ ≫ P.p ≅ τ ≫ P.p, Bicategory.whiskerLeftIso w η = Iso.refl _ ∧
      ∀ V (x : (St W).obj ⟨op V⟩),
        tot (cm(μ.b).map ((CoGrothendieck.ι (St P.B) V).map
          ((η.inv.as.app ⟨op V⟩).toNatTrans.app x))) ≫ (μ.total (cm(τ).obj ⟨V,x⟩)).hom =
          (μ.total (cm(τ).obj ⟨V,x⟩)).hom ≫ yoneda.map (E.hom.app ⟨V,x⟩) := by
  let A := cm((τ ≫ P.p) ≫ μ.b)
  let t := fun z => μ.total (cm(τ).obj z)
  have hn {z u} (f : z ⟶ u) : tot (A.map f) ≫ (t u).hom =
      (t z).hom ≫ yoneda.map ((cm(τ) ⋙ stableMapCurve Y n β).map f) := by
    unfold A
    erw [coGrothendieck_map_comp_map,coGrothendieck_map_comp_map]
    have h := μ.total_map (cm(τ).map f)
    erw [coGrothendieck_map_comp_map P.p μ.b] at h
    exact h
  obtain ⟨L,hL,hu,ht⟩ := bigJFixed_loop_total_nat A (cm(τ) ⋙ stableMapCurve Y n β) w E t
    (fun z => stableMapCurveBase (cm(τ).obj z))
    (fun z j => (stableMapCurveMark j (cm(τ).obj z)).1)
    (fun z => μ.total_base _) (fun z j => μ.total_mark _ j) hn hb hm hw
  obtain ⟨η,hη,ha⟩ := bigJFixed_loop_classified μ.toCurveStackModel (τ ≫ P.p) w L hL hu
  refine ⟨η,hη,fun V x => ?_⟩
  rw [ha]
  exact ht _
end HodgeAtoms.Stack
