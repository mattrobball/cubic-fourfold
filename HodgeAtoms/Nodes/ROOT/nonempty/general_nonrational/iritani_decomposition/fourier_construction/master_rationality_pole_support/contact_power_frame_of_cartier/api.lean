module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_jet_commutes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_tensor_frame_of_pair
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_tensor_frame_of_pair
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_jet_commutes
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans
public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack Scheme.Modules
open scoped MonoidalCategory

namespace HodgeAtoms

universe u

open Functor.Monoidal Functor.OplaxMonoidal MonoidalCategory
variable {E C U V : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
theorem contactPowerUnit {Q : StackInGroupoids.{u}} {w y : Q.toSchPseudofunctor.CoGrothendieck}
    (a : w ⟶ y) :
    (pullback a.base).map (InvertibleSheaf.trivialObjIsoUnit y.base).inv ≫
        (contactTransIso (stackFiniteLocallyFree_unit Q) a).hom =
      (pullbackObjUnitIso a.base).hom ≫ (InvertibleSheaf.trivialObjIsoUnit w.base).inv := by
  dsimp only [contactTransIso, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, stackFiniteLocallyFree_unit]
  rw [stackFiniteLocallyFree_trans_ofTrans (Z := Q)
    (fun z => (InvertibleSheaf.toFiniteLocallyFree z.base).obj (InvertibleSheaf.trivial z.base))
    (fun f => finiteLocallyFree_trivialPullbackIso f.base)
    (fun z => finiteLocallyFree_trivialPullbackIso_id z.base)
    (fun f g => finiteLocallyFree_trivialPullbackIso_comp f.base g.base) a]
  let h := FiniteLocallyFreeSheaf.pullback_obj_obj a.base
    ((InvertibleSheaf.toFiniteLocallyFree y.base).obj (InvertibleSheaf.trivial y.base))
  change _ ≫ eqToHom h.symm ≫ eqToHom h ≫ (InvertibleSheaf.pullbackTrivialObjIso a.base).hom = _
  simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, InvertibleSheaf.pullbackTrivialObjIso_def,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, ← Functor.map_comp_assoc,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id]


theorem contactPowerMark_eq (s : E ⟶ C) (t : U ⟶ V) {a b : U ⟶ E}
    {p q : V ⟶ C} (ha : t ≫ p = a ≫ s) (hb : t ≫ q = b ≫ s)
    {A : C.Modules} (i : (pullback p).obj A ≅ (pullback q).obj A) :
    (contactAlongMark s t ha hb i).hom =
      (pullbackComp a s ≪≫ pullbackCongr ha.symm ≪≫ (pullbackComp t p).symm).hom.app A ≫
      (pullback t).map i.hom ≫
      (pullbackComp b s ≪≫ pullbackCongr hb.symm ≪≫ (pullbackComp t q).symm).inv.app A := by
  rfl

end HodgeAtoms
