module
public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_product_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_differentials
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.section_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.relative_differential_base_change
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
open MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open scoped MonObj

/-- Transport the inverse action on a target through an intertwining map. -/
theorem fixedEvaluationAction_cancel {C D : Type*} [Category* C] [Category* D]
    (R : C ⥤ D) {A B : C} {V : D} (E : R.obj A ≅ V) (φ : V ⟶ V) [IsIso φ]
    (δ : A ⟶ B) (L : B ≅ B) (L' : A ≅ A)
    (hh : R.map L'.hom ≫ E.hom ≫ φ = E.hom) (hd : δ ≫ L.hom = L'.hom ≫ δ) :
    φ ≫ E.inv ≫ R.map δ ≫ R.map L.hom = E.inv ≫ R.map δ := by
  have hφ : φ ≫ E.inv ≫ R.map L'.hom = E.inv := by
    apply (cancel_mono (E.hom ≫ φ)).mp
    simp only [Category.assoc, hh, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← R.map_comp, hd, R.map_comp, ← Category.assoc E.inv, ← Category.assoc φ, hφ]

/-- For either marked evaluation, the differential from the target to
the fixed chart intertwines the forward target action and the inverse
linearization on cotangents. Both maps use canonical pullbacks. -/
theorem fixedMarkedEvaluationAction {S : Scheme.{0}} (G Y F : Over S)
    [GrpObj G] [ModObj G Y] (s : 𝟙_ (Over S) ⟶ G) (i : F ⟶ Y)
    {Z W : StackInGroupoids.{0}} {M : StackOver S} {P : StackOver G.left}
    (hZ : IsDeligneMumford Z) (hM : IsDeligneMumford M.X)
    (hW : IsDeligneMumford W) (hP : IsDeligneMumford P.X)
    (inc : StackInGroupoids.Hom Z M.X) (p a : StackInGroupoids.Hom P.X M.X)
    (q : StackInGroupoids.Hom W Z) (j : StackInGroupoids.Hom W P.X)
    (f : StackInGroupoids.Hom M.X (schemeStack Y.left))
    (v : StackInGroupoids.Hom P.X (schemeStack (G ⊗ Y).left))
    (hv : v.vcomp (schemeStackMap (fst G Y).left) = P.toBase)
    (hproj : p.vcomp f = v.vcomp (schemeStackMap (snd G Y).left))
    (hact : a.vcomp f = v.vcomp (schemeStackMap γ[G, Y].left))
    (c : Cell(W, M.X; q.vcomp inc, j.vcomp p))
    (ac : Cell(W, M.X; q.vcomp inc, j.vcomp a))
    (u : StackInGroupoids.Hom (schemeStack F.left) W)
    (hu : (u.vcomp j).vcomp P.toBase = schemeStackMap (F.hom ≫ s.left))
    (hi : (u.vcomp q).vcomp (inc.vcomp f) = schemeStackMap i.left)
    (hj : ((u.vcomp j).vcomp p).vcomp f = schemeStackMap i.left) :
    let hS := schemeStack_isDeligneMumford S
    let hG := schemeStack_isDeligneMumford G.left
    let hY := schemeStack_isDeligneMumford Y.left
    let hF := schemeStack_isDeligneMumford F.left
    let y := schemeStackMap Y.hom
    let g := schemeStackMap ((toUnit Y ≫ s) • (𝟙 Y)).left
    let z := schemeStackMap i.left
    let A := dmBaseDifferentials hY y
    let B := dmBaseDifferentials hM M.toBase
    let N := dmBaseDifferentials hP P.toBase
    ∀ (df : (dmModulePullback f hY hM).obj A ⟶ B)
      (dp : (dmModulePullback p hM hP).obj B ≅ N) (da : (dmModulePullback a hM hP).obj B ≅ N)
      (D : (dmModulePullback g hY hY).obj A ≅ A) (ha : z = z.vcomp g),
      DmRelativeDifferentialOnSections hS hY hS hM y M.toBase f df →
      DmRelativeDifferentialOnSections hS hM hG hP M.toBase P.toBase p dp.hom →
      DmRelativeDifferentialOnSections hS hM hG hP M.toBase P.toBase a da.hom →
      DmRelativeDifferentialOnSections hS hY hS hY y y g D.hom →
    let R := dmModulePullback u hW hF
    let C := dmModulePullback z hY hF
    let U := (dmModulePullback (inc.vcomp f) hY hZ).obj A
    let E := (dmModulePullbackComp u q hF hW hZ).app U ≪≫
      (dmModulePullbackComp (u.vcomp q) (inc.vcomp f) hF hZ hY).app A ≪≫
      (dmModulePullbackCongr hY hF hi).app A
    let φ := (dmModulePullbackCongr hY hF ha).hom.app A ≫
      (dmModulePullbackComp z g hF hY hY).inv.app A ≫ C.map D.hom
    let δ := (dmModulePullback q hZ hW).map ((dmModulePullbackComp inc f hZ hM hY).inv.app A ≫
      (dmModulePullback inc hM hZ).map df)
    let L := fixedModuleDescentIso inc j p a q q c ac hM hZ hP hW B (dp ≪≫ da.symm)
    φ ≫ E.inv ≫ R.map δ ≫ R.map L.hom = E.inv ≫ R.map δ := by
  intro hS hG hY hF y g z A B N df dp da D ha hdf hdp hda hD R C U E φ δ L
  let Q : StackOver G.left := ⟨schemeStack (G ⊗ Y).left, schemeStackMap (fst G Y).left⟩
  let hQ := schemeStack_isDeligneMumford (G ⊗ Y).left
  let r := schemeStackMap (snd G Y).left
  let t := schemeStackMap γ[G, Y].left
  have base (b : G ⊗ Y ⟶ Y) : (schemeStackMap b.left).vcomp y =
      Q.toBase.vcomp (schemeStackMap G.hom) := by
    change (schemeStackMap b.left).vcomp (schemeStackMap Y.hom) =
      (schemeStackMap (fst G Y).left).vcomp (schemeStackMap G.hom)
    rw [← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq, b.w, (fst G Y).w]
  obtain ⟨dr, dt, hdr, hdt⟩ := schemeActionRelativeDifferentials G Y
  obtain ⟨b, ab, hδ⟩ := fixedEvaluationDifferentials G.hom (M := M) (P := P) Y.hom
    (Q := Q) hZ hM hW hP hQ inc p a q j f r t v hv (base _) (base _) hproj hact c ac
    df dp da dr dt hdf hdp hda hdr hdt
  obtain ⟨σ, hs, hp, hg, hσ⟩ := fixedEvaluationProductSection G Y s
  have hb : u.vcomp (j.vcomp v) = z.vcomp σ := by
    apply hσ F i
    · rw [strongTrans_vcomp_assoc, strongTrans_vcomp_assoc, hv, ← strongTrans_vcomp_assoc, hu]
    · rw [strongTrans_vcomp_assoc, strongTrans_vcomp_assoc, ← hproj, ← strongTrans_vcomp_assoc j,
        ← strongTrans_vcomp_assoc, ← strongTrans_vcomp_assoc, hj]
  have hy : g.vcomp y = y := by
    unfold g y
    rw [← schemeStackMap_comp_eq, Over.w]
  let L' := fixedModuleDescentIso (inc.vcomp f) (j.vcomp v) r t q q b ab hY hZ hQ hW A
    (dr ≪≫ dt.symm)
  have hh : R.map L'.hom ≫ E.hom ≫ φ = E.hom :=
    fixedEvaluationDescent Y.hom Q hQ hZ hW hF (inc.vcomp f) (j.vcomp v) q r t u σ z hi
      g ha b ab (eqToIso hb) s.left hs hp hg hy dr dt D hdr hdt hD
  have : IsIso φ := by unfold φ; infer_instance
  exact fixedEvaluationAction_cancel R E φ δ L L' hh hδ

end HodgeAtoms
