module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting
import StacksFrontier.AlgebraicGeometry.Chow.NormalLineConeZeroSectionGysin
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback

public section
open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack _root_.AlgebraicGeometry
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Restricting the ambient scheme by a closed immersion gives a quotient
of the conormal sheaf on the same source. -/
theorem bigJFixed_conormal_epi {F Z Y : Scheme.{0}} {k : F ⟶ Z} {i : F ⟶ Y} {j : Z ⟶ Y}
    [IsClosedImmersion i] [IsClosedImmersion j] [IsClosedImmersion k]
    (h : k ≫ j = 𝟙 F ≫ i) : Epi (conormalSquareMap h) := by
  obtain ⟨φ,hφ,he⟩ := conormalSquareMap_spec h
  have key (J : Z.IdealSheafData) (hj : J = i.ker.comap j)
      (p : (Scheme.Modules.pullback j).obj i.ker.sheaf ⟶ J.sheaf)
      (hp : p ≫ J.sheafι = (Scheme.Modules.pullback j).map i.ker.sheafι ≫
        (Scheme.Modules.pullbackObjUnitIso j).hom) : Epi p := by
    subst J
    have ep : p = i.ker.pullbackSheafHom j := by
      rw [← cancel_mono (i.ker.comap j).sheafι, hp, Scheme.IdealSheafData.pullbackSheafHom_sheafι]
    rw [ep]
    exact i.ker.epi_pullbackSheafHom j
  have : Epi φ := key k.ker
    (Stacks.Chow.ker_eq_comap_ker_of_comp_eq j i k (h.trans (Category.id_comp _))) φ hφ
  rw [he]
  have : (Scheme.Modules.pullback k).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction k).isLeftAdjoint
  have := (Scheme.Modules.pullback k).preservesEpimorphisms_of_isLeftAdjoint
  have ep {M N : F.Modules} (e : M ≅ N) : Epi e.hom := IsIso.epi_of_iso _
  exact epi_comp' (ep ((Scheme.Modules.pullback (𝟙 F)).mapIso i.conormalObjIsoPullbackKer)) (epi_comp' (by infer_instance)
    (epi_comp' (by infer_instance) (epi_comp' (by infer_instance)
      (epi_comp' ((Scheme.Modules.pullback k).map_epi φ) (ep k.conormalObjIsoPullbackKer.symm)))))

/-- Ambient maps agreeing on the intermediate closed scheme induce the
same map to its conormal quotient, even if their ambient derivatives differ. -/
theorem bigJFixed_conormal_equal {P F Z Y : Scheme.{0}} {u : F ⟶ P}
    {k : F ⟶ Z} {i : F ⟶ Y} {j : Z ⟶ P} {a b : P ⟶ Y} {q : F ⟶ F}
    [IsClosedImmersion i] [IsClosedImmersion k] [IsClosedImmersion u]
    (ca : u ≫ a = q ≫ i) (cb : u ≫ b = q ≫ i)
    (h : k ≫ j = 𝟙 F ≫ u) (hab : j ≫ a = j ≫ b) :
    (Scheme.Modules.pullback (𝟙 F)).map (conormalSquareMap ca) ≫ conormalSquareMap h =
    (Scheme.Modules.pullback (𝟙 F)).map (conormalSquareMap cb) ≫ conormalSquareMap h := by
  have ha : k ≫ (j ≫ a) = (𝟙 F ≫ q) ≫ i := by rw [← Category.assoc,h,Category.assoc,ca,Category.assoc]
  have hb : k ≫ (j ≫ b) = (𝟙 F ≫ q) ≫ i := by rw [← hab,ha]
  rw [conormalSquareMap_pasting ca h ha, conormalSquareMap_pasting cb h hb,
    conormalSquareMap_congr ha hb hab rfl]
  rfl

/-- If an ambient symmetry fixes a closed family pointwise and its
difference from identity moves the entire ambient conormal, the relative
conormal of the smaller scheme in the family vanishes. -/
theorem bigJFixed_conormal_vanish {F Z Y : Scheme.{0}} {k : F ⟶ Z} {i : F ⟶ Y} {j : Z ⟶ Y}
    [IsClosedImmersion i] [IsClosedImmersion j] [IsClosedImmersion k]
    (h : k ≫ j = 𝟙 F ≫ i) {a b : Y ⟶ Y} (ca : i ≫ a = 𝟙 F ≫ i)
    (cb : i ≫ b = 𝟙 F ≫ i) (hab : j ≫ a = j ≫ b)
    (hd : let M : F.Modules := i.conormal.obj
          let A : (Scheme.Modules.pullback (𝟙 F)).obj M ⟶ M := conormalSquareMap ca
          let B : (Scheme.Modules.pullback (𝟙 F)).obj M ⟶ M := conormalSquareMap cb
          Epi (A - B)) :
    Limits.IsZero k.conormal.obj := by
  have hq := bigJFixed_conormal_epi h
  have : (Scheme.Modules.pullback (𝟙 F)).IsLeftAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 F)).isLeftAdjoint
  have := (Scheme.Modules.pullback (𝟙 F)).preservesEpimorphisms_of_isLeftAdjoint
  let M : F.Modules := i.conormal.obj
  let A : (Scheme.Modules.pullback (𝟙 F)).obj M ⟶ M := conormalSquareMap ca
  let B : (Scheme.Modules.pullback (𝟙 F)).obj M ⟶ M := conormalSquareMap cb
  have : Epi (A - B) := hd
  have he := (Scheme.Modules.pullback (𝟙 F)).map_epi (A - B)
  have hz : conormalSquareMap h = 0 := by
    apply (cancel_epi ((Scheme.Modules.pullback (𝟙 F)).map
      (A - B))).mp
    rw [Functor.map_sub, Preadditive.sub_comp, sub_eq_zero.mpr (bigJFixed_conormal_equal ca cb h hab),
      Limits.comp_zero]
  exact Limits.IsZero.of_epi_eq_zero (conormalSquareMap h) hz

end HodgeAtoms
