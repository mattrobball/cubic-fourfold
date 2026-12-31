module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_descends_affine_etale_representable_affine_square_compatible_descent_datum
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_descends_affine_etale_representable_affine_square_compatible_descend_section
public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- The affine descent square carries the map induced by the algebraic space's descent datum. -/
@[blueprint "finite_inertia_of_separated.finite_scheme_descends_affine_etale.representable.affine_square_compatible"]
theorem finite_scheme_descends_affine_etale_representable_affine_square_compatible
    {E : Scheme.{u}} {F : SchemePresheaf.{u}}
    (hF : IsAlgebraicSpace F) (q : F ⟶ yoneda.obj E)
    (U : E.Opens) (hU : IsAffineOpen U)
    (V : Scheme.{u}) (v : V ⟶ U)
    (hV : IsAffine V) (hv : Etale v) (hvsurj : Surjective v)
    (Z : Scheme.{u}) (f : Z ⟶ V)
    (iso : yoneda.obj Z ≅ pullback q
      (yoneda.map (v ≫ Scheme.Opens.ι U)))
    (hZ : IsAffine Z)
    (hcompat : iso.hom ≫ pullback.snd q
      (yoneda.map (v ≫ Scheme.Opens.ι U)) = yoneda.map f) :
    ∃ (Z' : Scheme.{u}) (f' : Z' ⟶ U) (g : Z ⟶ Z'),
      IsAffine Z' ∧ IsPullback f g v f' ∧
        ∃ (phi : yoneda.obj Z' ⟶ pullback q (yoneda.map (Scheme.Opens.ι U))),
          phi ≫ pullback.snd q (yoneda.map (Scheme.Opens.ι U)) = yoneda.map f' ∧
          iso.hom ≫ pullback.fst q
            (yoneda.map (v ≫ Scheme.Opens.ι U)) =
              yoneda.map g ≫ phi ≫ pullback.fst q (yoneda.map (Scheme.Opens.ι U)) ∧
          iso.hom ≫ pullback.snd q
            (yoneda.map (v ≫ Scheme.Opens.ι U)) ≫ yoneda.map v =
              yoneda.map g ≫ phi ≫ pullback.snd q (yoneda.map (Scheme.Opens.ι U)) := by
  classical
  obtain ⟨D, hD⟩ := finite_scheme_descends_affine_etale_representable_affine_square_compatible_descent_datum
    q U V v Z f iso hcompat
  let s : yoneda.obj Z ⟶ F :=
    iso.hom ≫ pullback.fst q (yoneda.map (v ≫ Scheme.Opens.ι U))
  have hsbase : s ≫ q = yoneda.map (f ≫ v ≫ Scheme.Opens.ι U) := by
    dsimp [s]
    rw [Category.assoc,
      pullback.condition (f := q) (g := yoneda.map (v ≫ Scheme.Opens.ι U)),
      ← Category.assoc, hcompat, ← Functor.map_comp]
  haveI : Flat v := (Etale.iff_flat_and_formallyUnramified.mp hv).1
  haveI : IsAffine U := hU
  haveI : IsAffine V := hV
  haveI : IsAffine Z := hZ
  haveI : IsAffine (Over.mk f).left := hZ
  obtain ⟨X₀, hX₀, hf, hfi⟩ :=
    TauCeti.DescentDatum.exists_isAffine_baseChange_hom_isIso (p := v) (X := Over.mk f) D
  letI : IsIso hf.hom := hfi
  set f' := X₀.hom with hf'def
  have hleft : hf.hom.left ≫ f = pullback.snd f' v := Over.w hf.hom
  set g := inv hf.hom.left ≫ pullback.fst f' v with hgdef
  have hcomm : f ≫ v = g ≫ f' := by
    rw [hgdef, Category.assoc, pullback.condition (f := f') (g := v), ← hleft,
      Category.assoc hf.hom.left f v, IsIso.inv_hom_id_assoc]
  let e : Z ≅ pullback f' v :=
    { hom := inv hf.hom.left, inv := hf.hom.left,
      hom_inv_id := IsIso.inv_hom_id _, inv_hom_id := IsIso.hom_inv_id _ }
  let i : Z ≅ pullback v f' := e ≪≫ pullbackSymmetry f' v
  have w₁ : i.hom ≫ pullback.fst v f' = f := by
    show (inv hf.hom.left ≫ (pullbackSymmetry f' v).hom) ≫ pullback.fst v f' = f
    rw [Category.assoc, pullbackSymmetry_hom_comp_fst, ← hleft, IsIso.inv_hom_id_assoc]
  have w₂ : i.hom ≫ pullback.snd v f' = g := by
    show (inv hf.hom.left ≫ (pullbackSymmetry f' v).hom) ≫ pullback.snd v f' = g
    rw [Category.assoc, pullbackSymmetry_hom_comp_snd, hgdef]
  have hpb : IsPullback f g v f' := IsPullback.of_iso_pullback ⟨hcomm⟩ i w₁ w₂
  obtain ⟨phi, hphi_snd, hphi_fst⟩ :=
    finite_scheme_descends_affine_etale_representable_affine_square_compatible_descend_section
      hF q (Scheme.Opens.ι U) v hv hvsurj f D f' hf s hsbase hD
  refine ⟨X₀.left, f', g, hX₀, hpb, phi, hphi_snd, ?_, ?_⟩
  · simpa [s, g] using hphi_fst.symm
  · calc
      iso.hom ≫ pullback.snd q (yoneda.map (v ≫ Scheme.Opens.ι U)) ≫ yoneda.map v =
          yoneda.map f ≫ yoneda.map v := by rw [← Category.assoc, hcompat]
      _ = yoneda.map (f ≫ v) := by rw [← Functor.map_comp]
      _ = yoneda.map (g ≫ f') := by rw [hpb.w]
      _ = yoneda.map g ≫ yoneda.map f' := by rw [← Functor.map_comp]
      _ = yoneda.map g ≫ phi ≫ pullback.snd q (yoneda.map (Scheme.Opens.ι U)) := by
        rw [hphi_snd]

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
