module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_exists
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coherent_connecting
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.cone_add
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.cone_diff
public section
universe w
open CategoryTheory CochainComplex DerivedCategory
namespace HodgeAtoms.CoherentConeMap
variable {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]
    {K L X Y : CochainComplex B ℤ} {f : K ⟶ L} {d : X ⟶ Y}
    {a : Q.obj K ⟶ Q.obj X} {b : Q.obj L ⟶ Q.obj Y}
    {c : Q.obj (mappingCone f) ⟶ Q.obj (mappingCone d)}
variable {U V : CochainComplex B ℤ} [U.IsKInjective] [V.IsKInjective] {r : U ⟶ V}

theorem pull_inv (h : CoherentConeMap f d a b c) [IsIso a] [IsIso b] [IsIso c]
    {u : K ⟶ U} {v : L ⟶ V} (H : Homotopy (f ≫ v) (u ≫ r))
    {s : X ⟶ U} {t : Y ⟶ V} (G : Homotopy (d ≫ t) (s ≫ r))
    {i : K ⟶ U} {j : L ⟶ V} (J : Homotopy (f ≫ j) (i ≫ r))
    (hi : Q.map i = Q.map u) (hj : Q.map j = Q.map v)
    (hjc : Q.map (mappingCone.mapOfHomotopy J) = c ≫ Q.map (mappingCone.mapOfHomotopy G)) :
    ∃ G' : Homotopy (d ≫ t) (s ≫ r), Q.map (mappingCone.mapOfHomotopy G') =
      CategoryTheory.inv c ≫ Q.map (mappingCone.mapOfHomotopy H) := by
  obtain ⟨ha⟩ := Stacks.EtaleCohomology.homotopy_of_Q_map_eq_of_isKInjective _ _ hi.symm
  obtain ⟨hb⟩ := Stacks.EtaleCohomology.homotopy_of_Q_map_eq_of_isKInjective _ _ hj.symm
  obtain ⟨z,hz⟩ := coneSpecialization_coneDiff H J ha hb
  let e := ((DerivedCategory.Q (C := B)).commShiftIso (1:ℤ))
  obtain ⟨z',ez⟩ := IsKInjective.Q_map_surjective (X⟦(1:ℤ)⟧) V
    (e.hom.app X ≫ CategoryTheory.inv (a⟦(1:ℤ)⟧') ≫ e.inv.app K ≫ Q.map z)
  obtain ⟨G',hG⟩ := coneSpecialization_coneAdd G z'
  refine ⟨G',?_⟩
  rw [← cancel_epi c,IsIso.hom_inv_id_assoc,hG,Functor.map_add,Functor.map_comp,Functor.map_comp,
    Preadditive.comp_add,hz,hjc,ez]
  congr 1
  have hc := h.connecting
  dsimp only [e]
  simp only [← Category.assoc]
  rw [Category.assoc c,hc]
  simp

theorem realize (h : CoherentConeMap f d a b c)
    {s : X ⟶ U} {t : Y ⟶ V} (G : Homotopy (d ≫ t) (s ≫ r)) :
    ∃ (u : K ⟶ U) (v : L ⟶ V) (H : Homotopy (f ≫ v) (u ≫ r)),
      Q.map u = a ≫ Q.map s ∧ Q.map v = b ≫ Q.map t ∧
      Q.map (mappingCone.mapOfHomotopy H) = c ≫ Q.map (mappingCone.mapOfHomotopy G) := by
  induction h with
  | ofHomotopy H =>
    refine ⟨_,_,H.compSquare G,Functor.map_comp _ _ _,Functor.map_comp _ _ _,?_⟩
    rw [mappingCone.mapOfHomotopy_comp,Functor.map_comp]
  | comp _ _ ih ik =>
    obtain ⟨i,j,J,hi,hj,hJ⟩ := ik G
    obtain ⟨u,v,H,hu,hv,hH⟩ := ih J
    exact ⟨u,v,H,by rw [hu,hi,Category.assoc],by rw [hv,hj,Category.assoc],
      by rw [hH,hJ,Category.assoc]⟩
  | @inv K L X Y f d a b c h _ _ _ ih =>
    obtain ⟨u,v,eu,ev,⟨H⟩⟩ := represent (f := d) (d := r)
      (a := CategoryTheory.inv a ≫ Q.map s) (b := CategoryTheory.inv b ≫ Q.map t)
      (by rw [← Category.assoc,h.inv.comm,Category.assoc,(ofHomotopy G).comm,Category.assoc])
    obtain ⟨i,j,J,hi,hj,hJ⟩ := ih H
    rw [eu,IsIso.hom_inv_id_assoc] at hi
    rw [ev,IsIso.hom_inv_id_assoc] at hj
    obtain ⟨H',eq⟩ := pull_inv h G H J hi hj hJ
    exact ⟨u,v,H',eu,ev,eq⟩

variable [IsGrothendieckAbelian.{w} B]

theorem diff (h : CoherentConeMap f d a b c)
    {c' : Q.obj (mappingCone f) ⟶ Q.obj (mappingCone d)} (k : CoherentConeMap f d a b c') :
    ∃ z : Q.obj (K⟦(1:ℤ)⟧) ⟶ Q.obj Y, c = c' +
      Q.map (show mappingCone f ⟶ K⟦(1:ℤ)⟧ from (mappingCone.triangle f).mor₃) ≫ z ≫ Q.map (mappingCone.inr d) := by
  obtain ⟨U,V,r,s,t,hu,hv,hs,ht,⟨H⟩⟩ := replacement d
  obtain ⟨u,v,G,eu,ev,eG⟩ := realize h H
  obtain ⟨i,j,J,ei,ej,eJ⟩ := realize k H
  obtain ⟨ha⟩ := Stacks.EtaleCohomology.homotopy_of_Q_map_eq_of_isKInjective _ _ (eu.trans ei.symm)
  obtain ⟨hb⟩ := Stacks.EtaleCohomology.homotopy_of_Q_map_eq_of_isKInjective _ _ (ev.trans ej.symm)
  obtain ⟨z,hz⟩ := coneSpecialization_coneDiff G J ha hb
  refine ⟨Q.map z ≫ CategoryTheory.inv (Q.map t),?_⟩
  rw [← cancel_mono (Q.map (mappingCone.mapOfHomotopy H)),Preadditive.add_comp,← eG,← eJ,
    Category.assoc, Category.assoc, (ofHomotopy H).inr,Category.assoc, IsIso.inv_hom_id_assoc]
  exact hz

theorem add (h : CoherentConeMap f d a b c) (z : Q.obj (K⟦(1:ℤ)⟧) ⟶ Q.obj Y) :
    CoherentConeMap f d a b (c +
      Q.map (show mappingCone f ⟶ K⟦(1:ℤ)⟧ from (mappingCone.triangle f).mor₃) ≫ z ≫ Q.map (mappingCone.inr d)) := by
  obtain ⟨U,V,r,s,t,hu,hv,hs,ht,⟨H⟩⟩ := replacement d
  obtain ⟨u,v,G,eu,ev,eG⟩ := realize h H
  obtain ⟨l,el⟩ := IsKInjective.Q_map_surjective _ V (z ≫ Q.map t)
  obtain ⟨J,eJ⟩ := coneSpecialization_coneAdd G l
  have k := (ofHomotopy J).comp (ofHomotopy H).inv
  rw [eu,ev,Category.assoc,Category.assoc,IsIso.hom_inv_id,IsIso.hom_inv_id,
    Category.comp_id,Category.comp_id,eJ,Functor.map_add,eG,Functor.map_comp,Functor.map_comp,el,
    Preadditive.add_comp,Category.assoc,IsIso.hom_inv_id,Category.comp_id,Category.assoc,
    Category.assoc,(ofHomotopy H).inv.inr,Category.assoc,IsIso.hom_inv_id_assoc] at k
  exact k

end HodgeAtoms.CoherentConeMap
