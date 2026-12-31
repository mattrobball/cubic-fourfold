module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_diff
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public section
open CategoryTheory CochainComplex DerivedCategory
universe w
namespace HodgeAtoms
variable {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]

theorem coneSpecialization_truncFactor {X Y Z : DerivedCategory B}
    (p : X ⟶ Y) [IsIso ((TStructure.t.truncGE (-1)).map p)]
    (b : X ⟶ Z) [Z.IsGE (-1)] : ∃! u : Y ⟶ Z, p ≫ u = b := by
  let t := TStructure.t (C := B)
  have : t.IsGE Z (-1) := by infer_instance
  have : IsIso ((t.truncGEπ (-1)).app Z) := (t.isGE_iff_isIso_truncGEπ_app _ _).mp this
  have nat {A D : DerivedCategory B} (f : A ⟶ D) : f ≫ (t.truncGEπ (-1)).app D =
      (t.truncGEπ (-1)).app A ≫ (t.truncGE (-1)).map f := (t.truncGEπ (-1)).naturality f
  refine ⟨(t.truncGEπ (-1)).app Y ≫ inv ((t.truncGE (-1)).map p) ≫ t.descTruncGE b (-1),?_,?_⟩
  · dsimp only
    rw [← Category.assoc, nat p,Category.assoc,IsIso.hom_inv_id_assoc,
      t.π_descTruncGE]
  · intro u hu
    have eq : (t.truncGE (-1)).map p ≫ (t.truncGE (-1)).map u = (t.truncGE (-1)).map b := by
      rw [← Functor.map_comp,hu]
    have eu : t.descTruncGE b (-1) ≫ (t.truncGEπ (-1)).app Z = (t.truncGE (-1)).map b := by
      apply t.from_truncGE_obj_ext
      rw [← Category.assoc,t.π_descTruncGE,nat b]
    rw [← cancel_mono ((t.truncGEπ (-1)).app Z),nat u,
      Category.assoc,Category.assoc,eu,← eq,IsIso.inv_hom_id_assoc]

namespace CoherentConeMap
variable [IsGrothendieckAbelian.{w} B] {X Y Y' U V : CochainComplex B ℤ}
    {d : X ⟶ Y} {d' : X ⟶ Y'} {i : U ⟶ V}
    {p : Q.obj Y ⟶ Q.obj Y'} {c : Q.obj (mappingCone d) ⟶ Q.obj (mappingCone d')}
    {a : Q.obj X ⟶ Q.obj U} {b : Q.obj Y ⟶ Q.obj V}
    {l : Q.obj (mappingCone d) ⟶ Q.obj (mappingCone i)}

theorem truncExtend (h : CoherentConeMap d d' (𝟙 _) p c)
    (k : CoherentConeMap d i a b l) [IsIso ((TStructure.t.truncGE (-1)).map p)]
    [(Q.obj V).IsGE (-1)] :
    ∃ (b' : Q.obj Y' ⟶ Q.obj V) (l' : Q.obj (mappingCone d') ⟶ Q.obj (mappingCone i)),
      CoherentConeMap d' i a b' l' ∧ p ≫ b' = b ∧ c ≫ l' = l := by
  obtain ⟨b',hb',_⟩ := coneSpecialization_truncFactor p b
  have hd := h.comm
  rw [Category.id_comp] at hd
  obtain ⟨l',hl'⟩ := exists_of_comm (f := d') (d := i) (b := b') (a := a)
    (by rw [← hd,Category.assoc,hb',k.comm])
  have hl := h.comp hl'
  rw [Category.id_comp,hb'] at hl
  obtain ⟨z,hz⟩ := k.diff hl
  refine ⟨b',_,hl'.add z,hb',?_⟩
  have hm : c ≫ Q.map (show mappingCone d' ⟶ X⟦(1:ℤ)⟧ from (mappingCone.triangle d').mor₃) =
      Q.map (mappingCone.triangle d).mor₃ := by
    apply (cancel_mono ((Q.commShiftIso (1:ℤ)).hom.app X)).mp
    simpa using h.connecting
  rw [Preadditive.comp_add,← Category.assoc c (Q.map _),hm,hz]

end CoherentConeMap
end HodgeAtoms
