module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Every point of the functor of points of a scheme is the scheme-point of an honest point. -/
private theorem schemePoint_surj_open (T : Scheme.{u}) (p : Points (yoneda.obj T)) :
    ∃ x : T, schemePoint T x = p := by
  refine Points.ind (fun fp => ?_) p
  obtain ⟨K, hK, ⟨e⟩⟩ := fp.isSpecOfField
  let _ := hK.toField
  let e : fp.S ≅ Spec (CommRingCat.of K) := e
  let s0 : fp.S := e.inv default
  let φ : fp.S ⟶ T := fp.x
  refine ⟨φ s0, Points.sound ⟨Spec (fp.S.residueField s0),
    ⟨fp.S.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
    Spec.map (φ.residueFieldMap s0), fp.S.fromSpecResidueField s0, ?_⟩⟩
  exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField φ s0

/-- A Zariski open cover of an open subscheme maps to an étale covering sieve in the lifted
small étale site. -/
@[blueprint "openRestriction_map_open_cover"]
theorem openRestriction_map_open_cover (Y : SchPseudofunctor.{u}) (U : Scheme.{u})
    (G : U.Opens ⥤ AlgebraicSpaceEtaleObject Y)
    (e : G ⋙ ({ obj := fun V => V.V
                map := fun f => EtaleSiteHom.φ f
                map_id := fun V => rfl
                map_comp := fun f g => rfl } :
        AlgebraicSpaceEtaleObject Y ⥤ AlgSpace.{u}) ≅
      U.restrictFunctor ⋙ Over.forget U ⋙ AlgSpace.ofScheme)
    {P : U.Opens} {ι : Type*} (V : ι → U.Opens) (f : ∀ i, V i ⟶ P)
    (h : Sieve.ofArrows V f ∈ Opens.grothendieckTopology U P) :
    Sieve.ofArrows (fun i => G.obj (V i)) (fun i => G.map (f i)) ∈
      etaleTopology Y (G.obj P) := by
  let F : AlgebraicSpaceEtaleObject Y ⥤ AlgSpace.{u} :=
    { obj := fun V => V.V
      map := fun f => EtaleSiteHom.φ f
      map_id := fun V => rfl
      map_comp := fun f g => rfl }
  have hpre : Presieve.ofArrows (fun i => G.obj (V i)) (fun i => G.map (f i)) ∈
      etalePrecoverage Y (G.obj P) := by
    have hcover_img : ∀ x : U, x ∈ (P : Set U) → ∃ i : ι, x ∈ (V i : Set U) := by
      intro x hx
      rw [Opens.mem_grothendieckTopology] at h
      obtain ⟨W, g, hS, hxW⟩ := h x hx
      obtain ⟨i, e, _⟩ := (Sieve.mem_ofArrows_iff V f g).mp hS
      exact ⟨i, e.le hxW⟩
    let R := U.restrictFunctor ⋙ Over.forget U
    refine ⟨fun W g hg => ?_, fun x => ?_⟩
    · let i := hg.idx
      have hfac : g = eqToHom hg.obj_idx.symm ≫ G.map (f i) := hg.eq_eqToHom_comp_hom_idx
      rw [hfac]
      change IsEtaleSpaceHom
        (EtaleSiteHom.φ (eqToHom hg.obj_idx.symm) ≫ EtaleSiteHom.φ (G.map (f i)))
      have hmidEtale : Etale (R.map (f i)) := by
        change Etale (U.homOfLE (f i).le)
        infer_instance
      have hmid : IsEtaleSpaceHom (AlgSpace.ofScheme.map (R.map (f i))) :=
        (schemeYoneda_morphism_isEtale_iff (R.obj P) (R.obj (V i)) (R.map (f i))).1
          hmidEtale
      have hnat : EtaleSiteHom.φ (G.map (f i)) ≫ (e.app P).hom =
          (e.app (V i)).hom ≫ AlgSpace.ofScheme.map (R.map (f i)) := by
        have h1 := e.hom.naturality (f i)
        rw [show (U.restrictFunctor ⋙ Over.forget U ⋙ AlgSpace.ofScheme).map (f i) =
          AlgSpace.ofScheme.map (R.map (f i)) from rfl] at h1
        exact h1
      have hcomp : EtaleSiteHom.φ (G.map (f i)) =
          (e.app (V i)).hom ≫ AlgSpace.ofScheme.map (R.map (f i)) ≫ (e.app P).inv := by
        calc EtaleSiteHom.φ (G.map (f i))
            = EtaleSiteHom.φ (G.map (f i)) ≫ (e.app P).hom ≫ (e.app P).inv := by
                rw [Iso.hom_inv_id, Category.comp_id]
          _ = ((e.app (V i)).hom ≫ AlgSpace.ofScheme.map (R.map (f i))) ≫ (e.app P).inv := by
                rw [← Category.assoc, hnat]
          _ = _ := Category.assoc _ _ _
      rw [hcomp]
      have hiso := isEtaleSpaceHom_comp ((e.app (V i)).hom ≫ AlgSpace.ofScheme.map (R.map (f i)))
          (e.app P).inv
          (isEtaleSpaceHom_comp _ _ (iso_isEtaleSpaceHom (e.app (V i))) hmid)
          (iso_isEtaleSpaceHom (e.app P).symm)
      exact isEtaleSpaceHom_comp (EtaleSiteHom.φ (eqToHom hg.obj_idx.symm)) _
        (iso_isEtaleSpaceHom (F.mapIso (eqToIso hg.obj_idx.symm))) hiso
    · let xS : Points (yoneda.obj (R.obj P)) := Points.map (e.app P).hom.hom x
      obtain ⟨z, hz⟩ := schemePoint_surj_open (R.obj P) xS
      obtain ⟨i, hi⟩ := hcover_img z.1 z.2
      let zi : R.obj (V i) := ⟨z.1, hi⟩
      have hRmap : R.map (f i) zi = z := by
        apply Subtype.ext
        change ((U.homOfLE (f i).le) zi).val = z.val
        rw [Scheme.homOfLE_apply]
      let y : Points (G.obj (V i)).V.obj :=
        Points.map (e.app (V i)).inv.hom (schemePoint (R.obj (V i)) zi)
      have hNat : (EtaleSiteHom.φ (G.map (f i))).hom ≫ (e.app P).hom.hom =
          (e.app (V i)).hom.hom ≫ (AlgSpace.ofScheme.map (R.map (f i))).hom :=
        congrArg (fun q => q.hom) (e.hom.naturality (f i))
      have hy : Points.map (e.app (V i)).hom.hom y =
          schemePoint (R.obj (V i)) zi := by
        change Points.map (e.app (V i)).hom.hom
          (Points.map (e.app (V i)).inv.hom (schemePoint (R.obj (V i)) zi)) = _
        have hi2 : (e.app (V i)).inv.hom ≫ (e.app (V i)).hom.hom = 𝟙 _ := by
          simpa using congrArg (fun q => q.hom) (Iso.inv_hom_id (e.app (V i)))
        rw [← pointsMap_comp (e.app (V i)).inv.hom
          (e.app (V i)).hom.hom (schemePoint (R.obj (V i)) zi)]
        rw [hi2]
        exact pointsMap_id _ _
      have himage : Points.map (e.app P).hom.hom
          (Points.map (EtaleSiteHom.φ (G.map (f i))).hom y) =
          Points.map (e.app P).hom.hom x := by
        rw [← pointsMap_comp (EtaleSiteHom.φ (G.map (f i))).hom
          (e.app P).hom.hom y]
        rw [hNat]
        rw [pointsMap_comp (e.app (V i)).hom.hom
          (AlgSpace.ofScheme.map (R.map (f i))).hom y]
        rw [hy]
        change Points.map (yoneda.map (R.map (f i)))
          (schemePoint (R.obj (V i)) zi) = Points.map (e.app P).hom.hom x
        rw [schemePoint_map, hRmap]
        exact hz
      have hcancel : Points.map (EtaleSiteHom.φ (G.map (f i))).hom y = x := by
        have hh := congrArg (Points.map (e.app P).inv.hom) himage
        have hi3 : (e.app P).hom.hom ≫ (e.app P).inv.hom = 𝟙 _ := by
          simpa using congrArg (fun q => q.hom) (Iso.hom_inv_id (e.app P))
        simpa only [← pointsMap_comp, Category.assoc, hi3, Category.comp_id,
          pointsMap_id] using hh
      exact ⟨G.obj (V i), G.map (f i), ⟨i⟩, y, hcancel⟩
  exact Precoverage.generate_mem_toGrothendieck hpre

end HodgeAtoms.Stack
