module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_compat_spec
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl.api
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_scheme
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeDegreeOneQuotientEqQuasicoherent

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The inclusions `t` over `S` and `t'` over `S'` commute with `θ` after pullback along `f`. -/
def IsInclSquare {T S S' : Scheme.{u}} (E E' : FiniteLocallyFreeSheaf T) (θ : E' ⟶ E)
    (f : S' ⟶ S) (π : S ⟶ T) (π' : S' ⟶ T) (hsq : f ≫ π = π' ≫ 𝟙 T)
    (L : InvertibleSheaf S) (L' : InvertibleSheaf S')
    (eLine : (FiniteLocallyFreeSheaf.pullback f).obj
        ((InvertibleSheaf.toFiniteLocallyFree _).obj L) ≅
      (InvertibleSheaf.toFiniteLocallyFree _).obj L')
    (t : L.obj ⟶ (Scheme.Modules.pullback π).obj E.obj)
    (t' : L'.obj ⟶ (Scheme.Modules.pullback π').obj E'.obj) : Prop :=
    eLine.inv.hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f
        ((InvertibleSheaf.toFiniteLocallyFree _).obj L)) ≫
      (Scheme.Modules.pullback f).map t ≫
      (Scheme.Modules.pullbackComp f π).hom.app E.obj ≫
      (Scheme.Modules.pullbackCongr hsq).hom.app E.obj ≫
      (Scheme.Modules.pullbackComp π' (𝟙 T)).inv.app E.obj ≫
      (Scheme.Modules.pullback π').map ((Scheme.Modules.pullbackId T).hom.app E.obj) =
    t' ≫ (Scheme.Modules.pullback π').map θ.hom

/-- Unfolding equation for `IsInclSquare`. -/
theorem isInclSquare_iff {T S S' : Scheme.{u}} (E E' : FiniteLocallyFreeSheaf T) (θ : E' ⟶ E)
    (f : S' ⟶ S) (π : S ⟶ T) (π' : S' ⟶ T) (hsq : f ≫ π = π' ≫ 𝟙 T)
    (L : InvertibleSheaf S) (L' : InvertibleSheaf S')
    (eLine : (FiniteLocallyFreeSheaf.pullback f).obj
        ((InvertibleSheaf.toFiniteLocallyFree _).obj L) ≅
      (InvertibleSheaf.toFiniteLocallyFree _).obj L')
    (t : L.obj ⟶ (Scheme.Modules.pullback π).obj E.obj)
    (t' : L'.obj ⟶ (Scheme.Modules.pullback π').obj E'.obj) :
    IsInclSquare E E' θ f π π' hsq L L' eLine t t' ↔
    eLine.inv.hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f
        ((InvertibleSheaf.toFiniteLocallyFree _).obj L)) ≫
      (Scheme.Modules.pullback f).map t ≫
      (Scheme.Modules.pullbackComp f π).hom.app E.obj ≫
      (Scheme.Modules.pullbackCongr hsq).hom.app E.obj ≫
      (Scheme.Modules.pullbackComp π' (𝟙 T)).inv.app E.obj ≫
      (Scheme.Modules.pullback π').map ((Scheme.Modules.pullbackId T).hom.app E.obj) =
    t' ≫ (Scheme.Modules.pullback π').map θ.hom := by
  simp only [IsInclSquare]

/-- C0: a map into `W` is recovered from its dual, over a free scheme. -/
private theorem inclOfDual {X : Scheme.{u}} (O L V W : FiniteLocallyFreeSheaf X)
    (h : L = O.dual) (Q : V ⟶ O) (e : V ≅ W.dual) (incl : L ⟶ W)
    (hd : e.hom ≫ FiniteLocallyFreeSheaf.dualFunctor.map (X := Opposite.op W) (Y := Opposite.op L)
        incl.op =
      Q ≫ (FiniteLocallyFreeSheaf.evalIso O).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map (X := Opposite.op O.dual) (Y := Opposite.op L)
          (eqToHom h).op) :
    (eqToIso h).hom ≫
      FiniteLocallyFreeSheaf.dualFunctor.map (X := Opposite.op O) (Y := Opposite.op V) Q.op ≫
      (FiniteLocallyFreeSheaf.dualFunctor.mapIso e.op).symm.hom ≫
      (FiniteLocallyFreeSheaf.evalIso W).inv = incl := by
  subst h
  have h1 : FiniteLocallyFreeSheaf.dualFunctor.map (X := Opposite.op W) (Y := Opposite.op O.dual)
      incl.op = e.inv ≫ Q ≫ (FiniteLocallyFreeSheaf.evalIso O).hom := by
    refine (Iso.eq_inv_comp e).2 (hd.trans ?_)
    refine congrArg (Q ≫ ·) ?_
    exact (congrArg ((FiniteLocallyFreeSheaf.evalIso O).hom ≫ ·)
      (FiniteLocallyFreeSheaf.dualFunctor.map_id (Opposite.op O.dual))).trans (Category.comp_id _)
  have h3 := FiniteLocallyFreeSheaf.evalIso_hom_dual_comp_dualFunctor_map O
  have h4 : incl ≫ (FiniteLocallyFreeSheaf.evalIso W).hom =
      FiniteLocallyFreeSheaf.dualFunctor.map (X := Opposite.op O) (Y := Opposite.op V) Q.op ≫
        FiniteLocallyFreeSheaf.dualFunctor.map (X := Opposite.op V) (Y := Opposite.op W.dual)
          e.inv.op := by
    refine (FiniteLocallyFreeSheaf.evalIso_naturality incl).trans ?_
    refine (congrArg (fun m : W.dual ⟶ O.dual.dual =>
      (FiniteLocallyFreeSheaf.evalIso O.dual).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map (X := Opposite.op O.dual.dual)
          (Y := Opposite.op W.dual) m.op) h1).trans ?_
    have h5 : FiniteLocallyFreeSheaf.dualFunctor.map (X := Opposite.op O.dual.dual)
          (Y := Opposite.op W.dual)
          (e.inv ≫ Q ≫ (FiniteLocallyFreeSheaf.evalIso O).hom).op =
        FiniteLocallyFreeSheaf.dualFunctor.map (X := Opposite.op O.dual.dual)
            (Y := Opposite.op O) (FiniteLocallyFreeSheaf.evalIso O).hom.op ≫
          FiniteLocallyFreeSheaf.dualFunctor.map (X := Opposite.op O) (Y := Opposite.op V) Q.op ≫
          FiniteLocallyFreeSheaf.dualFunctor.map (X := Opposite.op V) (Y := Opposite.op W.dual)
            e.inv.op := by
      rw [op_comp, op_comp, Functor.map_comp, Functor.map_comp, Category.assoc]
    refine (congrArg ((FiniteLocallyFreeSheaf.evalIso O.dual).hom ≫ ·) h5).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ _) h3).trans (Category.id_comp _)
  refine (Category.id_comp _).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (Iso.comp_inv_eq (FiniteLocallyFreeSheaf.evalIso W)).2 h4.symm

/-- `t : L ⟶ π^* E` is the inclusion dual to the quotient `s : π^* E^∨ ⟶ O(1)`. -/
def IsTautIncl {T S : Scheme.{u}} (E : FiniteLocallyFreeSheaf T) (π : S ⟶ T)
    (O1 L : InvertibleSheaf S)
    (h1eq : (InvertibleSheaf.toFiniteLocallyFree _).obj L =
      ((InvertibleSheaf.toFiniteLocallyFree _).obj O1).dual)
    (s : (Scheme.Modules.pullback π).obj E.dual.obj ⟶ O1.obj)
    (t : L.obj ⟶ (Scheme.Modules.pullback π).obj E.obj) : Prop :=
  (show ((InvertibleSheaf.toFiniteLocallyFree _).obj L) ⟶
          (FiniteLocallyFreeSheaf.pullback π).obj E from
        (eqToIso (show (InvertibleSheaf.toFiniteLocallyFree _).obj L =
            FiniteLocallyFreeSheaf.dualFunctor.obj
              (Opposite.op ((InvertibleSheaf.toFiniteLocallyFree _).obj O1)) from h1eq)).hom ≫
        FiniteLocallyFreeSheaf.dualFunctor.map
          (X := Opposite.op ((InvertibleSheaf.toFiniteLocallyFree _).obj O1))
          (Y := Opposite.op ((FiniteLocallyFreeSheaf.pullback π).obj E.dual))
          (ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual) ≫
            s)).op ≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (FiniteLocallyFreeSheaf.pullbackDualIso π E).op).symm.hom ≫
        (FiniteLocallyFreeSheaf.evalIso ((FiniteLocallyFreeSheaf.pullback π).obj E)).inv).hom ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E) = t

/-- C1: the dual equation for every model gives `IsTautIncl`, over free schemes. -/
theorem isTautIncl_of_dual_eq {T S : Scheme.{u}} (E : FiniteLocallyFreeSheaf T) (π : S ⟶ T)
    (O1 L : InvertibleSheaf S)
    (h1eq : (InvertibleSheaf.toFiniteLocallyFree _).obj L =
      ((InvertibleSheaf.toFiniteLocallyFree _).obj O1).dual)
    (s : (Scheme.Modules.pullback π).obj E.dual.obj ⟶ O1.obj)
    (t : L.obj ⟶ (Scheme.Modules.pullback π).obj E.obj)
    (hd : ∀ (inclf : (InvertibleSheaf.toFiniteLocallyFree _).obj L ⟶
          (FiniteLocallyFreeSheaf.pullback π).obj E)
        (_ : inclf.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E) = t)
        (Q : (FiniteLocallyFreeSheaf.pullback π).obj E.dual ⟶
          (InvertibleSheaf.toFiniteLocallyFree _).obj O1)
        (_ : Q.hom = eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual) ≫ s),
      (FiniteLocallyFreeSheaf.pullbackDualIso π E).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map inclf.op =
        Q ≫ (FiniteLocallyFreeSheaf.evalIso ((InvertibleSheaf.toFiniteLocallyFree _).obj O1)).hom ≫
          FiniteLocallyFreeSheaf.dualFunctor.map
            (X := Opposite.op (FiniteLocallyFreeSheaf.dual
              ((InvertibleSheaf.toFiniteLocallyFree _).obj O1)))
            (Y := Opposite.op ((InvertibleSheaf.toFiniteLocallyFree _).obj L))
            (eqToHom h1eq).op) :
    IsTautIncl E π O1 L h1eq s t := by
  let inclf : (InvertibleSheaf.toFiniteLocallyFree _).obj L ⟶
      (FiniteLocallyFreeSheaf.pullback π).obj E :=
    ObjectProperty.homMk (t ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E).symm)
  have hi : inclf.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E) = t :=
    (Category.assoc _ _ _).trans
      ((congrArg (t ≫ ·) ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans (Category.comp_id t))
  have hz := inclOfDual ((InvertibleSheaf.toFiniteLocallyFree _).obj O1)
    ((InvertibleSheaf.toFiniteLocallyFree _).obj L)
    ((FiniteLocallyFreeSheaf.pullback π).obj E.dual) ((FiniteLocallyFreeSheaf.pullback π).obj E)
    h1eq (ObjectProperty.homMk (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual) ≫ s))
    (FiniteLocallyFreeSheaf.pullbackDualIso π E) inclf (hd inclf hi _ rfl)
  exact (congrArg (fun m : (InvertibleSheaf.toFiniteLocallyFree _).obj L ⟶
      (FiniteLocallyFreeSheaf.pullback π).obj E =>
    m.hom ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E)) hz).trans hi

/-- C: the tautological inclusion of `E` is dual to its degree-one quotient. -/
theorem schemeTautologicalIncl_isTautIncl {T : Scheme.{u}} (E : FiniteLocallyFreeSheaf T) :
    IsTautIncl (S := (Scheme.Modules.projectiveBundle ((dualQuasicoherent E).obj : T.Modules))) E
      (Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules))
      (schemeTautologicalO1 (dualQuasicoherent E)) (schemeTautologicalLine (dualQuasicoherent E))
      (ObjectProperty.FullSubcategory.ext
        (InvertibleSheaf.dual_obj (schemeTautologicalO1 (dualQuasicoherent E))))
      (schemeDegreeOneQuotient E) (schemeTautologicalIncl E) :=
  isTautIncl_of_dual_eq
    (S := (Scheme.Modules.projectiveBundle ((dualQuasicoherent E).obj : T.Modules))) E
    (Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules))
    (schemeTautologicalO1 (dualQuasicoherent E)) (schemeTautologicalLine (dualQuasicoherent E))
    (ObjectProperty.FullSubcategory.ext
      (InvertibleSheaf.dual_obj (schemeTautologicalO1 (dualQuasicoherent E))))
    (schemeDegreeOneQuotient E) (schemeTautologicalIncl E)
    (fun inclf hi Q hQ => schemeTautologicalIncl_dual_eq_api E _ inclf hi Q hQ)

/-- Commuting quotient squares give commuting inclusion squares, over `𝟙 T`. -/
theorem schemeTautInclCompat_isInclSquare {T S S' : Scheme.{u}}
    (E E' : FiniteLocallyFreeSheaf T) (θ : E' ⟶ E)
    (f : S' ⟶ S) (π : S ⟶ T) (π' : S' ⟶ T) (hsq : f ≫ π = π' ≫ 𝟙 T)
    (O1 L : InvertibleSheaf S) (O1' L' : InvertibleSheaf S')
    (h1eq : (InvertibleSheaf.toFiniteLocallyFree _).obj L =
      ((InvertibleSheaf.toFiniteLocallyFree _).obj O1).dual)
    (h2eq : (InvertibleSheaf.toFiniteLocallyFree _).obj L' =
      ((InvertibleSheaf.toFiniteLocallyFree _).obj O1').dual)
    (i : (InvertibleSheaf.pullback f).obj O1 ≅ O1')
    (M M' : T.Modules) (hM : E.dual.obj = M) (hM' : E'.dual.obj = M')
    (φ : (Scheme.Modules.pullback (𝟙 T)).obj M ⟶ M')
    (q : (Scheme.Modules.pullback π).obj M ⟶ O1.obj)
    (q' : (Scheme.Modules.pullback π').obj M' ⟶ O1'.obj)
    (hspec : IsTautSquare (𝟙 T) f π π' hsq M M' O1 O1' φ q q' i)
    (hψ : ((FiniteLocallyFreeSheaf.pullbackId T).hom.app E.dual ≫
        FiniteLocallyFreeSheaf.dualFunctor.map θ.op :
        (FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E.dual ⟶ E'.dual).hom =
      eqToHom ((FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T) E.dual).trans
        (congrArg (Scheme.Modules.pullback (𝟙 T)).obj hM)) ≫ φ ≫ eqToHom hM'.symm)
    (s : (Scheme.Modules.pullback π).obj E.dual.obj ⟶ O1.obj)
    (hs : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual) ≫ s =
      eqToHom ((FiniteLocallyFreeSheaf.pullback_obj_obj π E.dual).trans
        (congrArg (Scheme.Modules.pullback π).obj hM)) ≫ q)
    (s' : (Scheme.Modules.pullback π').obj E'.dual.obj ⟶ O1'.obj)
    (hs' : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj π' E'.dual) ≫ s' =
      eqToHom ((FiniteLocallyFreeSheaf.pullback_obj_obj π' E'.dual).trans
        (congrArg (Scheme.Modules.pullback π').obj hM')) ≫ q')
    (eLine : (FiniteLocallyFreeSheaf.pullback f).obj
        ((InvertibleSheaf.toFiniteLocallyFree _).obj L) ≅
      (InvertibleSheaf.toFiniteLocallyFree _).obj L')
    (heLine : ∀ h3 : (FiniteLocallyFreeSheaf.pullback f).obj
          ((InvertibleSheaf.toFiniteLocallyFree _).obj O1) =
        (InvertibleSheaf.toFiniteLocallyFree _).obj ((InvertibleSheaf.pullback f).obj O1),
      eLine = (FiniteLocallyFreeSheaf.pullback f).mapIso (eqToIso h1eq) ≪≫
        FiniteLocallyFreeSheaf.pullbackDualIso f ((InvertibleSheaf.toFiniteLocallyFree _).obj O1) ≪≫
        (FiniteLocallyFreeSheaf.dualFunctor.mapIso
          (eqToIso h3 ≪≫ (InvertibleSheaf.toFiniteLocallyFree _).mapIso i).op).symm ≪≫
        (eqToIso h2eq).symm)
    (t : L.obj ⟶ (Scheme.Modules.pullback π).obj E.obj)
    (ht : IsTautIncl E π O1 L h1eq s t)
    (t' : L'.obj ⟶ (Scheme.Modules.pullback π').obj E'.obj)
    (ht' : IsTautIncl E' π' O1' L' h2eq s' t') :
    IsInclSquare E E' θ f π π' hsq L L' eLine t t' :=
  by
  have hspec' := (isTautSquare_iff (𝟙 T) f π π' hsq M M' O1 O1' φ q q' i).1 hspec
  simp only [Category.assoc] at hspec'
  exact schemeTautInclCompat_of_spec E E' θ f π π' hsq O1 L O1' L' h1eq h2eq i M M' hM hM' φ q q'
    hspec' hψ s hs s' hs' eLine heLine t ht t' ht'



/-- The degree-one quotient of `E` is the canonical quotient of its quasi-coherent dual. -/
private theorem quotientCompat_id_quot {T : Scheme.{u}} (E : FiniteLocallyFreeSheaf T)
    (h : E.dual.obj = (dualQuasicoherent E).obj) :
    eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj
        (Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules)) E.dual) ≫
        schemeDegreeOneQuotient E =
      eqToHom ((FiniteLocallyFreeSheaf.pullback_obj_obj _ E.dual).trans
          (congrArg (Scheme.Modules.pullback
            (Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules))).obj h)) ≫
        schemeQuasicoherentDegreeOneQuotient (dualQuasicoherent E) := by
  have key : schemeDegreeOneQuotient E =
      eqToHom (congrArg (Scheme.Modules.pullback
        (Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules))).obj h) ≫
        schemeQuasicoherentDegreeOneQuotient (dualQuasicoherent E) :=
    (schemeDegreeOneQuotient_eq_quasicoherent E).trans (Category.id_comp _).symm
  exact (congrArg (eqToHom _ ≫ ·) key).trans (eqToHom_trans_assoc _ _ _)

/-- The dual of `θ`, followed by the identity comparison, is the module morphism `φ`. -/
private theorem quotientCompat_id_psi {T : Scheme.{u}} (E E' : FiniteLocallyFreeSheaf T)
    (θ : E' ⟶ E)
    (φ : (Scheme.Modules.pullback (𝟙 T)).obj (dualQuasicoherent E).obj ⟶
      (dualQuasicoherent E').obj)
    (hφ : φ = (Scheme.Modules.pullbackId T).hom.app (dualQuasicoherent E).obj ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map θ.op).hom) :
    ((FiniteLocallyFreeSheaf.pullbackId T).hom.app E.dual ≫
        FiniteLocallyFreeSheaf.dualFunctor.map θ.op :
        (FiniteLocallyFreeSheaf.pullback (𝟙 T)).obj E.dual ⟶ E'.dual).hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 T) E.dual) ≫ φ :=
  (congrArg (· ≫ (FiniteLocallyFreeSheaf.dualFunctor.map θ.op).hom)
    (FiniteLocallyFreeSheaf.pullbackId_app_hom_hom T E.dual)).trans
    ((Category.assoc _ _ _).trans (congrArg (eqToHom _ ≫ ·) hφ.symm))


/-- The tautological inclusions commute with `θ` under the map of projective bundles. -/
theorem schemeTautologicalIncl_id_epi_compat {T : Scheme.{u}} (E E' : FiniteLocallyFreeSheaf T) (θ : E' ⟶ E)
    (φ : (Scheme.Modules.pullback (𝟙 T)).obj (dualQuasicoherent E).obj ⟶ (dualQuasicoherent E').obj) [Epi φ]
    (hφ : φ = (Scheme.Modules.pullbackId T).hom.app (dualQuasicoherent E).obj ≫
      (FiniteLocallyFreeSheaf.dualFunctor.map θ.op).hom) :
    IsInclSquare (S := (Scheme.Modules.projectiveBundle ((dualQuasicoherent E).obj : T.Modules))) (S' := (Scheme.Modules.projectiveBundle ((dualQuasicoherent E').obj : T.Modules))) E E' θ (@Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T) (dualQuasicoherent E).obj (dualQuasicoherent E').obj (dualQuasicoherent E).property (dualQuasicoherent E').property φ ‹Epi φ›) (Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules)) (Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E').obj : T.Modules)) (Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ (𝟙 T) (dualQuasicoherent E).obj (dualQuasicoherent E').obj φ)
      (schemeTautologicalLine (dualQuasicoherent E)) (schemeTautologicalLine (dualQuasicoherent E')) (schemeTautologicalLine_id_epi (dualQuasicoherent E) (dualQuasicoherent E') φ)
      (schemeTautologicalIncl E) (schemeTautologicalIncl E') :=
  schemeTautInclCompat_isInclSquare (S := (Scheme.Modules.projectiveBundle ((dualQuasicoherent E).obj : T.Modules))) (S' := (Scheme.Modules.projectiveBundle ((dualQuasicoherent E').obj : T.Modules))) E E' θ (@Scheme.Modules.projectiveBundleMap.{u} T T (𝟙 T) (dualQuasicoherent E).obj (dualQuasicoherent E').obj (dualQuasicoherent E).property (dualQuasicoherent E').property φ ‹Epi φ›) (Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E).obj : T.Modules)) (Scheme.Modules.projectiveBundleπ ((dualQuasicoherent E').obj : T.Modules)) (Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ (𝟙 T) (dualQuasicoherent E).obj (dualQuasicoherent E').obj φ)
    (schemeTautologicalO1 (dualQuasicoherent E)) (schemeTautologicalLine (dualQuasicoherent E)) (schemeTautologicalO1 (dualQuasicoherent E')) (schemeTautologicalLine (dualQuasicoherent E'))
    (ObjectProperty.FullSubcategory.ext (InvertibleSheaf.dual_obj (schemeTautologicalO1 (dualQuasicoherent E)))) (ObjectProperty.FullSubcategory.ext (InvertibleSheaf.dual_obj (schemeTautologicalO1 (dualQuasicoherent E'))))
    (schemeTautologicalO1_id_epi (dualQuasicoherent E) (dualQuasicoherent E') φ) (dualQuasicoherent E).obj (dualQuasicoherent E').obj (dualQuasicoherent_obj E).symm (dualQuasicoherent_obj E').symm φ
    (schemeQuasicoherentDegreeOneQuotient (dualQuasicoherent E)) (schemeQuasicoherentDegreeOneQuotient (dualQuasicoherent E'))
    (schemeTautologicalO1_id_epi_spec (dualQuasicoherent E) (dualQuasicoherent E') φ)
    ((quotientCompat_id_psi E E' θ φ hφ).trans (congrArg (eqToHom _ ≫ ·) (Category.comp_id φ).symm))
    (schemeDegreeOneQuotient E) (quotientCompat_id_quot E (dualQuasicoherent_obj E).symm)
    (schemeDegreeOneQuotient E') (quotientCompat_id_quot E' (dualQuasicoherent_obj E').symm)
    (schemeTautologicalLine_id_epi (dualQuasicoherent E) (dualQuasicoherent E') φ) (fun h3 => schemeTautologicalLine_id_epi_eq (dualQuasicoherent E) (dualQuasicoherent E') φ
      _ _ h3)
    (schemeTautologicalIncl E) (schemeTautologicalIncl_isTautIncl E) (schemeTautologicalIncl E') (schemeTautologicalIncl_isTautIncl E')

end HodgeAtoms.Stack
