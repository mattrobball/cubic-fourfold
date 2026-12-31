module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.evaluation_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_chain_rule
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
import HodgeAtoms.Nodes.Concepts.ulift_discrete_hom_subsingleton
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_laws.pasting
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.section_laws
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The differential of an equivariant evaluation intertwines the descents
of the two relative cotangent modules along any fixed inclusion. -/
theorem fixedEvaluationDifferentials {S G : Scheme.{0}} (g : G ⟶ S)
    {Z W : StackInGroupoids.{0}} {M : StackOver S} {P : StackOver G}
    {Y : Scheme.{0}} (y : Y ⟶ S) {Q : StackOver G}
    (hZ : IsDeligneMumford Z) (hM : IsDeligneMumford M.X)
    (hW : IsDeligneMumford W) (hP : IsDeligneMumford P.X)
    (hQ : IsDeligneMumford Q.X)
    (i : StackInGroupoids.Hom Z M.X) (p a : StackInGroupoids.Hom P.X M.X)
    (q : StackInGroupoids.Hom W Z) (j : StackInGroupoids.Hom W P.X)
    (f : StackInGroupoids.Hom M.X (schemeStack Y))
    (r t : StackInGroupoids.Hom Q.X (schemeStack Y))
    (v : StackInGroupoids.Hom P.X Q.X)
    (hv : v.vcomp Q.toBase = P.toBase)
    (hr : r.vcomp (schemeStackMap y) = Q.toBase.vcomp (schemeStackMap g))
    (ht : t.vcomp (schemeStackMap y) = Q.toBase.vcomp (schemeStackMap g))
    (η : p.vcomp f = v.vcomp r) (θ : a.vcomp f = v.vcomp t)
    (c : Cell(W, M.X; q.vcomp i, j.vcomp p)) (ac : Cell(W, M.X; q.vcomp i, j.vcomp a)) :
    let hS := schemeStack_isDeligneMumford S
    let hG := schemeStack_isDeligneMumford G
    let hY := schemeStack_isDeligneMumford Y
    let A := dmBaseDifferentials hY (schemeStackMap y)
    let B := dmBaseDifferentials hM M.toBase
    let C := dmBaseDifferentials hQ Q.toBase
    let D := dmBaseDifferentials hP P.toBase
    ∀ (df : (dmModulePullback f hY hM).obj A ⟶ B)
      (dp : (dmModulePullback p hM hP).obj B ≅ D) (da : (dmModulePullback a hM hP).obj B ≅ D)
      (dr : (dmModulePullback r hY hQ).obj A ≅ C) (dt : (dmModulePullback t hY hQ).obj A ≅ C),
      DmRelativeDifferentialOnSections hS hY hS hM (schemeStackMap y) M.toBase f df →
      DmRelativeDifferentialOnSections hS hM hG hP M.toBase P.toBase p dp.hom →
      DmRelativeDifferentialOnSections hS hM hG hP M.toBase P.toBase a da.hom →
      DmRelativeDifferentialOnSections hS hY hG hQ (schemeStackMap y) Q.toBase r dr.hom →
      DmRelativeDifferentialOnSections hS hY hG hQ (schemeStackMap y) Q.toBase t dt.hom →
    ∃ (b : Cell(W, schemeStack Y; q.vcomp (i.vcomp f), (j.vcomp v).vcomp r))
      (ab : Cell(W, schemeStack Y; q.vcomp (i.vcomp f), (j.vcomp v).vcomp t)),
    let δ := (dmModulePullback q hZ hW).map ((dmModulePullbackComp i f hZ hM hY).inv.app A ≫
      (dmModulePullback i hM hZ).map df)
    δ ≫ (fixedModuleDescentIso i j p a q q c ac hM hZ hP hW B (dp ≪≫ da.symm)).hom =
      (fixedModuleDescentIso (i.vcomp f) (j.vcomp v) r t q q b ab hY hZ hQ hW A
        (dr ≪≫ dt.symm)).hom ≫ δ := by
  intro hS hG hY A B C D df dp da dr dt hdf hdp hda hdr hdt
  let idG := Pseudofunctor.StrongTrans.id (schemeStack G).toSchPseudofunctor
  obtain ⟨dv, hdv⟩ := (dmRelativeDifferentialOnSquare hG hQ hG hP Q.toBase P.toBase v idG
    (eqToIso hv ≪≫ (Pseudofunctor.StrongTrans.rightUnitor P.toBase).symm)).exists
  let cell (x : StackInGroupoids.Hom P.X M.X) (z : StackInGroupoids.Hom Q.X (schemeStack Y))
      (cx : Cell(W, M.X; q.vcomp i, j.vcomp x)) (hx : x.vcomp f = v.vcomp z) :
      Cell(W, schemeStack Y; q.vcomp (i.vcomp f), (j.vcomp v).vcomp z) :=
    (Pseudofunctor.StrongTrans.associator q i f).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) cx f ≪≫
      Pseudofunctor.StrongTrans.associator j x f ≪≫
      eqToIso (congrArg (fun h => j.vcomp h) hx) ≪≫
      (Pseudofunctor.StrongTrans.associator j v z).symm
  have base (x : StackInGroupoids.Hom P.X M.X) (z : StackInGroupoids.Hom Q.X (schemeStack Y))
      (hx : x.vcomp f = v.vcomp z)
      (hz : z.vcomp (schemeStackMap y) = Q.toBase.vcomp (schemeStackMap g)) :
      (x.vcomp f).vcomp (schemeStackMap y) = P.toBase.vcomp (schemeStackMap g) := by
    rw [hx, strongTrans_vcomp_assoc, hz, ← strongTrans_vcomp_assoc, hv]
  refine ⟨cell p r c η, cell a t ac θ,
    fixedModuleDescentIso_evaluation hZ hM hW hP hY hQ i p a q j f r t v _ c ac _ _
      (Iso.refl _) (eqToIso η) (eqToIso θ) ?_ df dp da dr dt dv ?_ ?_⟩
  · intro x z
    refine ⟨fun α β => ?_⟩
    ext U u
    exact uliftDiscrete_hom_subsingleton _ _
  · exact dmRelativeDifferentialOnSections_unique hS hY hG hP (schemeStackMap y) P.toBase
      (p.vcomp f) (schemeStackMap g) (eqToIso (base p r η hr))
      (dmRelativeDifferentialChainRule hG hS hS hP hM hY P.toBase M.toBase (schemeStackMap y)
        p f hdp hdf)
      (dmRelativeDifferentialOnSections_twoIso hS hY hG hP (schemeStackMap y) P.toBase
        (eqToIso η) _ (dmRelativeDifferentialChainRule hG hG hS hP hQ hY P.toBase Q.toBase
          (schemeStackMap y) v r hdv hdr))
  · exact dmRelativeDifferentialOnSections_unique hS hY hG hP (schemeStackMap y) P.toBase
      (a.vcomp f) (schemeStackMap g) (eqToIso (base a t θ ht))
      (dmRelativeDifferentialChainRule hG hS hS hP hM hY P.toBase M.toBase (schemeStackMap y)
        a f hda hdf)
      (dmRelativeDifferentialOnSections_twoIso hS hY hG hP (schemeStackMap y) P.toBase
        (eqToIso θ) _ (dmRelativeDifferentialChainRule hG hG hS hP hQ hY P.toBase Q.toBase
          (schemeStackMap y) v t hdv hdt))

end HodgeAtoms
