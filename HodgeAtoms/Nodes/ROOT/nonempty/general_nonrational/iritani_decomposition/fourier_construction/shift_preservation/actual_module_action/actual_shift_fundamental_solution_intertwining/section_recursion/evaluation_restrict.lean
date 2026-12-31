module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_action
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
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
/-- Move an intertwining relation along the comparison between an
iterated pullback and the pullback on the fixed scheme. -/
theorem fixedEvaluationAction_restrict {C D : Type*} [Category* C] [Category* D]
    {H J : C ⥤ D} (k : H ≅ J) {A B : C} {V : D} (E : J.obj A ≅ V)
    (φ : V ⟶ V) (δ : A ⟶ B) (L : H.obj B ⟶ H.obj B)
    (h : φ ≫ (k.app A ≪≫ E).inv ≫ H.map δ ≫ L = (k.app A ≪≫ E).inv ≫ H.map δ) :
    φ ≫ E.inv ≫ J.map δ ≫ (k.inv.app B ≫ L ≫ k.hom.app B) = E.inv ≫ J.map δ := by
  have hh := congrArg (fun x => x ≫ k.hom.app B) h
  simp only [Iso.trans_inv, Iso.app_inv, Category.assoc] at hh
  rw [← Category.assoc (k.inv.app A), ← k.inv.naturality δ,
    ← Category.assoc (k.inv.app A), ← k.inv.naturality δ] at hh
  simpa only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id] using hh

/-- Restrict the marked evaluation square to the given fixed chart.
The differential now depends on the inclusion and the mark alone. -/
theorem fixedMarkedEvaluationChart {S : Scheme.{0}} (G Y F : Over S)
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
    (q' : StackInGroupoids.Hom W Z) (hq : q' = q)
    (ac : Cell(W, M.X; q'.vcomp inc, j.vcomp a))
    (w : StackInGroupoids.Hom (schemeStack F.left) Z)
    (u : StackInGroupoids.Hom (schemeStack F.left) W) (hw : u.vcomp q = w)
    (hu : (u.vcomp j).vcomp P.toBase = schemeStackMap (F.hom ≫ s.left))
    (hi : w.vcomp (inc.vcomp f) = schemeStackMap i.left)
    (hj : (u.vcomp j).vcomp p = w.vcomp inc) :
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
    let E := (dmModulePullbackComp w (inc.vcomp f) hF hZ hY).app A ≪≫
      (dmModulePullbackCongr hY hF hi).app A
    let φ := (dmModulePullbackCongr hY hF ha).hom.app A ≫
      (dmModulePullbackComp z g hF hY hY).inv.app A ≫ C.map D.hom
    let δ := (dmModulePullbackComp inc f hZ hM hY).inv.app A ≫
      (dmModulePullback inc hM hZ).map df
    let H := dmModulePullback w hZ hF
    let k := dmModulePullbackComp u q hF hW hZ ≪≫ dmModulePullbackCongr hZ hF hw
    let X := (dmModulePullback inc hM hZ).obj B
    let L := fixedModuleDescentIso inc j p a q q' c ac hM hZ hP hW B (dp ≪≫ da.symm) ≪≫
      (dmModulePullbackCongr hZ hW hq).app X
    let α := k.inv.app X ≫ R.map L.hom ≫ k.hom.app X
    φ ≫ E.inv ≫ H.map δ ≫ α = E.inv ≫ H.map δ := by
  subst q' w
  intro hS hG hY hF y g z A B N df dp da D ha hdf hdp hda hD R C E φ δ H k X L α
  have hj' : ((u.vcomp j).vcomp p).vcomp f = schemeStackMap i.left := by
    rw [hj, strongTrans_vcomp_assoc, hi]
  have he := fixedMarkedEvaluationAction G Y F s i (M := M) (P := P) hZ hM hW hP
    inc p a q j f v hv hproj hact c ac u hu hi hj' df dp da D ha hdf hdp hda hD
  dsimp only [α, L, k, Iso.trans_hom, Iso.trans_inv, Iso.app_hom, NatTrans.comp_app]
  rw [dmModulePullbackCongr_def, dmModulePullbackCongr_def, eqToIso_refl, eqToIso_refl]
  simp only [Iso.refl_inv, Iso.refl_hom, NatTrans.id_app, Category.id_comp, Category.comp_id]
  exact fixedEvaluationAction_restrict (dmModulePullbackComp u q hF hW hZ) E φ δ
    (R.map (fixedModuleDescentIso inc j p a q q c ac hM hZ hP hW B (dp ≪≫ da.symm)).hom) he

end HodgeAtoms
