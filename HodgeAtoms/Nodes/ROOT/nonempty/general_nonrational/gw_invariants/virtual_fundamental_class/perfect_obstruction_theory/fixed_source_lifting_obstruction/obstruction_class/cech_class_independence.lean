module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.cech_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.section_difference_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.cech_class

public section

open CategoryTheory Limits Opposite

namespace HodgeAtoms.Stack

universe w v u

/-- Changing local sections of an additive pseudo-torsor does not change its degree-one
Čech cohomology class on any family of a site with finite products. -/
@[blueprint "HodgeAtoms.Stack.affineEtalePseudoTorsorCechClass_eq"]
theorem affineEtalePseudoTorsorCechClass_eq
    {C : Type u} [Category.{v} C] [HasFiniteProducts C] {J : GrothendieckTopology C}
    {F : Sheaf J AddCommGrpCat.{w}} {ι : Type w}
    (P : HodgeAtoms.PseudoTorsor ((abelianSheafToGrpSheaf J).obj F))
    (U : ι → C) (s t : ∀ i, P.sheaf.obj.obj (op (U i))) :
    P.sectionDifferenceCechClass U s = P.sectionDifferenceCechClass U t := by
  let K := (cechComplexFunctor U).obj F.obj
  let d : ∀ i, F.obj.obj (op (U i)) := fun i =>
    ((abelianSheafToGrpSheafObjEquiv F (op (U i))).symm
      (P.sectionDifference (t i) (s i))).toAdd
  let a : K.X 0 := AddCommGrpCat.uliftZMultiplesAddEquiv _ <|
    Pi.lift fun q : Fin 1 → ι =>
      (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm
        (F.obj.map (Pi.π (U ∘ q) 0).op (d (q 0)))
  have hD (i : ι) :
      F.obj.map (Pi.lift (fun _ : Fin 1 => 𝟙 (U i))).op
        (Pi.π (fun q : Fin 1 → ι => F.obj.obj (op (∏ᶜ (U ∘ q)))) (fun _ => i) a) = d i := by
    dsimp [a]
    erw [← AddCommGrpCat.uliftZMultiplesAddEquiv_comp]
    erw [Pi.lift_comp_π]
    erw [AddEquiv.apply_symm_apply]
    rw [← Functor.map_comp_apply, ← op_comp]
    erw [Pi.lift_comp_π]
    simp
  have hsec (i : ι) :
      abelianSheafToGrpSheafObjEquiv F (op (U i)) (.ofAdd (d i)) • s i = t i := by
    have he : abelianSheafToGrpSheafObjEquiv F (op (U i)) (.ofAdd (d i)) =
        P.sectionDifference (t i) (s i) := by
      dsimp [d]
      exact (abelianSheafToGrpSheafObjEquiv F (op (U i))).apply_symm_apply _
    rw [he]
    exact ((HodgeAtoms.PseudoTorsor.sectionDifference_laws P).1 (t i) (s i)
      (P.sectionDifference (t i) (s i))).1 rfl
  have hcochain : P.sectionDifferenceCechCochain U t =
      P.sectionDifferenceCechCochain U s - K.d 0 1 a := by
    have htrans := (P.sectionDifferenceCechCochain_laws U s).2.1 a
    convert htrans using 1
    congr 1
    funext i
    dsimp
    rw [hD i, hsec i]
  let E := AddCommGrpCat.uliftZMultiplesAddEquiv
  let zs := (E (K.X 1)).symm (P.sectionDifferenceCechCochain U s)
  let zt := (E (K.X 1)).symm (P.sectionDifferenceCechCochain U t)
  let za := (E (K.X 0)).symm a
  have hzt : zt = zs - za ≫ K.d 0 1 := by
    apply (E (K.X 1)).injective
    dsimp [zt, zs, za]
    simpa only [E, map_sub, AddCommGrpCat.uliftZMultiplesAddEquiv_comp,
      AddEquiv.apply_symm_apply] using hcochain
  have hcycle (r : ∀ i, P.sheaf.obj.obj (op (U i))) :
      (E (K.X 1)).symm (P.sectionDifferenceCechCochain U r) ≫ K.d 1 2 = 0 := by
    apply ConcreteCategory.hom_ext
    intro x
    change K.d 1 2 (((E (K.X 1)).symm (P.sectionDifferenceCechCochain U r)).hom x) = 0
    have hδ : K.d 1 2 (P.sectionDifferenceCechCochain U r) = 0 :=
      (P.sectionDifferenceCechCochain_laws U r).1
    have hx : ((E (K.X 1)).symm (P.sectionDifferenceCechCochain U r)).hom x =
        x.down • P.sectionDifferenceCechCochain U r :=
      AddCommGrpCat.uliftZMultiplesAddEquiv_symm_apply_hom_apply (K.X 1)
        (P.sectionDifferenceCechCochain U r) x
    rw [hx, map_zsmul, hδ, zsmul_zero]
  have hboundary : (za ≫ K.d 0 1) ≫ K.d 1 2 = 0 := by
    rw [Category.assoc, K.d_comp_d, comp_zero]
  have hLift :
      K.liftCycles' zt 2 (by rfl) (hcycle t) =
        K.liftCycles' zs 2 (by rfl) (hcycle s) -
          K.liftCycles' (za ≫ K.d 0 1) 2 (by rfl) hboundary := by
    apply (cancel_mono (K.iCycles 1)).1
    apply ConcreteCategory.hom_ext
    intro x
    have hx : zt.hom x = (zs - za ≫ K.d 0 1).hom x :=
      congrArg (fun f => f x) hzt
    have hs : (K.iCycles 1).hom ((K.liftCycles' zs 2 (by rfl) (hcycle s)).hom x) = zs.hom x := by
      have h := congrArg (fun f => f x) (K.liftCycles_i zs 2 (by simp) (hcycle s))
      simpa only [ConcreteCategory.comp_apply] using h
    have hb : (K.iCycles 1).hom
        ((K.liftCycles' (za ≫ K.d 0 1) 2 (by rfl) hboundary).hom x) =
        (za ≫ K.d 0 1).hom x := by
      have h := congrArg (fun f => f x)
        (K.liftCycles_i (za ≫ K.d 0 1) 2 (by simp) hboundary)
      simpa only [ConcreteCategory.comp_apply] using h
    rw [AddCommGrpCat.hom_sub, AddMonoidHom.sub_apply] at hx
    simp only [ConcreteCategory.comp_apply, HomologicalComplex.liftCycles_i]
    change zt.hom x = (K.iCycles 1).hom
      ((K.liftCycles' zs 2 (by rfl) (hcycle s) -
        K.liftCycles' (za ≫ K.d 0 1) 2 (by rfl) hboundary).hom x)
    rw [AddCommGrpCat.hom_sub, AddMonoidHom.sub_apply, map_sub, hs, hb]
    exact hx
  have hπboundary :
      K.liftCycles' (za ≫ K.d 0 1) 2 (by rfl) hboundary ≫ K.homologyπ 1 = 0 := by
    exact K.liftCycles_homologyπ_eq_zero_of_boundary
      (za ≫ K.d 0 1) 2 (by simp) za rfl
  rw [P.sectionDifferenceCechClass_apply U s, P.sectionDifferenceCechClass_apply U t]
  apply congrArg (E (K.homology 1))
  rw [hLift]
  apply ConcreteCategory.hom_ext
  intro x
  simp only [ConcreteCategory.comp_apply]
  have hb : (K.homologyπ 1).hom
      ((K.liftCycles' (za ≫ K.d 0 1) 2 (by rfl) hboundary).hom x) = 0 := by
    have hx := congrArg (fun f => f x) hπboundary
    change (K.homologyπ 1).hom
      ((K.liftCycles' (za ≫ K.d 0 1) 2 (by rfl) hboundary).hom x) = 0 at hx
    exact hx
  change (K.homologyπ 1).hom ((K.liftCycles' zs 2 (by rfl) (hcycle s)).hom x) =
    (K.homologyπ 1).hom ((K.liftCycles' zs 2 (by rfl) (hcycle s) -
      K.liftCycles' (za ≫ K.d 0 1) 2 (by rfl) hboundary).hom x)
  rw [AddCommGrpCat.hom_sub, AddMonoidHom.sub_apply, map_sub]
  rw [hb, sub_zero]

end HodgeAtoms.Stack
