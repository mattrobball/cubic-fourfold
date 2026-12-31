module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_inr
public import TauCeti.Algebra.Homology.DerivedCategory.MappingCone
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CoefficientChangeTrace
public import StacksFrontier.CategoryTheory.Sites.Cohomology.MayerVietoris.CanonicalMapOfASquare
public section
universe w
open CategoryTheory CochainComplex DerivedCategory
namespace HodgeAtoms.CoherentConeMap
variable {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    {K L X Y : CochainComplex B ℤ} {f : K ⟶ L} {d : X ⟶ Y}
    {a : Q.obj K ⟶ Q.obj X} {b : Q.obj L ⟶ Q.obj Y}
    {c : Q.obj (mappingCone f) ⟶ Q.obj (mappingCone d)}

theorem represent [X.IsKInjective] [Y.IsKInjective] (w : Q.map f ≫ b = a ≫ Q.map d) :
    ∃ (u : K ⟶ X) (v : L ⟶ Y), Q.map u = a ∧ Q.map v = b ∧
      Nonempty (Homotopy (f ≫ v) (u ≫ d)) := by
  obtain ⟨u,rfl⟩ := IsKInjective.Q_map_surjective K X a
  obtain ⟨v,rfl⟩ := IsKInjective.Q_map_surjective L Y b
  exact ⟨u,v,rfl,rfl,Stacks.EtaleCohomology.homotopy_of_Q_map_eq_of_isKInjective _ _
    (by rw [Functor.map_comp, Functor.map_comp,w])⟩

variable [IsGrothendieckAbelian.{w} B]

theorem replacement (d : X ⟶ Y) :
    ∃ (U V : CochainComplex B ℤ) (r : U ⟶ V) (s : X ⟶ U) (t : Y ⟶ V),
      U.IsKInjective ∧ V.IsKInjective ∧ QuasiIso s ∧ QuasiIso t ∧
      Nonempty (Homotopy (d ≫ t) (s ≫ r)) := by
  obtain ⟨U,s,hu,hs⟩ := Stacks.Cohomology.MayerVietoris.exists_quasiIso_isKInjective B X
  obtain ⟨V,t,hv,ht⟩ := Stacks.Cohomology.MayerVietoris.exists_quasiIso_isKInjective B Y
  obtain ⟨r,hr⟩ := IsKInjective.Q_map_surjective U V
    (CategoryTheory.inv (Q.map s) ≫ Q.map d ≫ Q.map t)
  exact ⟨U,V,r,s,t,hu,hv,hs,ht,Stacks.EtaleCohomology.homotopy_of_Q_map_eq_of_isKInjective _ _
    (by rw [Functor.map_comp, Functor.map_comp,hr,IsIso.hom_inv_id_assoc])⟩

theorem exists_of_comm (w : Q.map f ≫ b = a ≫ Q.map d) :
    ∃ c, CoherentConeMap f d a b c := by
  obtain ⟨U,V,r,s,t,hu,hv,hs,ht,⟨H⟩⟩ := replacement d
  have h := ofHomotopy H
  obtain ⟨u,v,eu,ev,⟨G⟩⟩ := represent (f := f) (d := r) (a := a ≫ Q.map s)
    (b := b ≫ Q.map t) (by rw [← Category.assoc,w,Category.assoc,h.comm,Category.assoc])
  have e := (ofHomotopy G).comp h.inv
  rw [eu,ev,Category.assoc,Category.assoc,IsIso.hom_inv_id,IsIso.hom_inv_id,
    Category.comp_id,Category.comp_id] at e
  exact ⟨_,e⟩

end HodgeAtoms.CoherentConeMap
