module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Module.LinearMap.Defs

public section

open CategoryTheory

namespace HodgeAtoms

universe u v

/-- An R-module packaging over two fixed cochain complexes and a fixed family
of degree maps: R-module structures on every degree group and R-linear degree
maps whose underlying additive maps agree with the fixed degree maps. The two
complexes and the degree-map family are parameters of the structure, not data
chosen by an element; an element is only the module structures, the linear
maps, and their pointwise agreement with the fixed family. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_twist_comparison.cech_level_quasi_isomorphism.ordered_cech_unit_degree_family_data"]
structure OrderedCechUnitDegreeFamily (R : Type u) [CommRing R]
    (source target : CochainComplex AddCommGrpCat.{v} ℕ)
    (degreeMap : ∀ q : ℕ, source.X q ⟶ target.X q) where
  sourceModules : ∀ q : ℕ, Module R ↑(source.X q)
  targetModules : ∀ q : ℕ, Module R ↑(target.X q)
  linearMaps : ∀ q : ℕ, @LinearMap R R _ _ (RingHom.id R)
    ↑(source.X q) ↑(target.X q) _ _ (sourceModules q) (targetModules q)
  /-- Pointwise agreement of the linear maps with the fixed degree maps. This
  stays a field because being such a package includes satisfying the
  agreement; `linearMap_apply_eq` below is its separate-theorem API form. -/
  linearMap_apply : ∀ (q : ℕ) (x : ↑(source.X q)), linearMaps q x = (degreeMap q).hom x

/-- The fixed source complex, as a parameter accessor so that `D.source`
keeps working for a package `D`. Transparent by design: a pure parameter projection. -/
abbrev OrderedCechUnitDegreeFamily.source {R : Type u} [CommRing R]
    {source target : CochainComplex AddCommGrpCat.{v} ℕ}
    {degreeMap : ∀ q : ℕ, source.X q ⟶ target.X q}
    (_ : OrderedCechUnitDegreeFamily R source target degreeMap) :
    CochainComplex AddCommGrpCat.{v} ℕ :=
  source

/-- The fixed target complex, as a parameter accessor so that `D.target`
keeps working for a package `D`. Transparent by design: a pure parameter projection. -/
abbrev OrderedCechUnitDegreeFamily.target {R : Type u} [CommRing R]
    {source target : CochainComplex AddCommGrpCat.{v} ℕ}
    {degreeMap : ∀ q : ℕ, source.X q ⟶ target.X q}
    (_ : OrderedCechUnitDegreeFamily R source target degreeMap) :
    CochainComplex AddCommGrpCat.{v} ℕ :=
  target

/-- The fixed degree-map family, as a parameter accessor so that
`D.degreeMap` keeps working for a package `D`. Transparent by design: a pure parameter projection. -/
abbrev OrderedCechUnitDegreeFamily.degreeMap {R : Type u} [CommRing R]
    {source target : CochainComplex AddCommGrpCat.{v} ℕ}
    {degreeMap : ∀ q : ℕ, source.X q ⟶ target.X q}
    (_ : OrderedCechUnitDegreeFamily R source target degreeMap) :
    ∀ q : ℕ, source.X q ⟶ target.X q :=
  degreeMap

/-- The linear maps of a package agree pointwise with the fixed degree maps
(the separate-theorem form of the `linearMap_apply` field). -/
theorem OrderedCechUnitDegreeFamily.linearMap_apply_eq {R : Type u} [CommRing R]
    {source target : CochainComplex AddCommGrpCat.{v} ℕ}
    {degreeMap : ∀ q : ℕ, source.X q ⟶ target.X q}
    (D : OrderedCechUnitDegreeFamily R source target degreeMap) (q : ℕ)
    (x : ↑(source.X q)) :
    D.linearMaps q x = (degreeMap q).hom x :=
  D.linearMap_apply q x

end HodgeAtoms
